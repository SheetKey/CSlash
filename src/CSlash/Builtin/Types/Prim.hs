{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE RankNTypes #-}

module CSlash.Builtin.Types.Prim where

import {-# SOURCE #-} CSlash.Types.TyThing (mkATyCon, mkAKiCon, aRow)
import {-# SOURCE #-} CSlash.Core.Type (buildSynTyCon, typeKind)
import CSlash.Core.Rep
import CSlash.Core.Kind

import CSlash.Cs.Pass

import CSlash.Core.TyCon

import CSlash.Types.Var
import CSlash.Types.Name
import CSlash.Types.SrcLoc
import CSlash.Types.Unique

import CSlash.Builtin.Uniques
import CSlash.Builtin.Names
import CSlash.Utils.Misc ( changeLast )
import CSlash.Utils.Panic ( panic, assertPpr )
import CSlash.Utils.Outputable
import CSlash.Utils.Trace

import CSlash.Data.FastString
import Data.Char

{- *********************************************************************
*                                                                      *
             Building blocks
*                                                                      *
********************************************************************* -}

mkPrimTc :: FastString -> Unique -> (forall p. TyCon p) -> Name
mkPrimTc = mkGenPrimTc UserSyntax

mkGenPrimTc :: BuiltInSyntax -> FastString -> Unique -> (forall p. TyCon p) -> Name
mkGenPrimTc built_in_syntax occ key tycon
  =  mkWiredInName cSLASH_PRIM
                  (mkTcOccFS occ)
                  key
                  (mkATyCon tycon)
                  built_in_syntax

mkPrimKc :: FastString -> Unique -> (forall p. ([KiVar p], KiCon p)) -> Name
mkPrimKc = mkGenPrimKc UserSyntax

mkGenPrimKc :: BuiltInSyntax -> FastString -> Unique -> (forall p. ([KiVar p], KiCon p)) -> Name
mkGenPrimKc built_in_syntax occ key kicon
  = mkWiredInName cSLASH_PRIM
    (mkKcOccFS occ)
    key
    (mkAKiCon kicon)
    built_in_syntax

mkPrimRow :: FastString -> FastString -> Unique -> Name
mkPrimRow con row key
  = mkWiredInName cSLASH_PRIM
    (mkRowOccFS con row)
    key
    aRow
    UserSyntax

{- *********************************************************************
*                                                                      *
           Primitive type constructors
*                                                                      *
********************************************************************* -}

primTyCons :: [TyCon p]
primTyCons = unexposedPrimTyCons ++ primPrimTyCons ++ builtInPrimTyCons

unexposedPrimTyCons :: [TyCon p]
unexposedPrimTyCons = [ eqTyCon ]

-- PrimTyCons in CSL.Prim
primPrimTyCons :: [TyCon p]
primPrimTyCons = []

-- PrimTyCons in CSL.BuiltIn
builtInPrimTyCons :: [TyCon p]
builtInPrimTyCons
  = [ fUNTyCon, ioTyCon, integerTyCon ]

primKiCons :: [([KiVar p], KiCon p)]
primKiCons = builtInPrimKiCons

builtInPrimKiCons :: [([KiVar p], KiCon p)]
builtInPrimKiCons
  = [ case fromIntegerKiCon of (a, b, _) -> (a, b) ]

{- *********************************************************************
*                                                                      *
                Type variables
*                                                                      *
********************************************************************* -}

mkTemplateKindVar :: KiVar p
mkTemplateKindVar = mkKiVar $ mk_kv_name 0 "k"

mkTemplateKindVars :: Int -> [KiVar p]
mkTemplateKindVars i
  = [ mkKiVar (mk_kv_name u ('k' : show u))
    | u <- [0..(i-1)]
    ]

mkTemplateKindVarsRes :: Int -> ([KiVar p], KiVar p)
mkTemplateKindVarsRes i
  = ( [ mkKiVar (mk_kv_name u ('k' : show u))
      | u <- [0..(i-1)]
      ]
    , mkKiVar (mk_kv_name i ('k' : show i)) )

-- Look at call sites: this should change in the future:
-- The first fun kind should ALWAYS be UKd, not a kv!
mkTemplateFunKindVars :: Int -> [KiVar p]
mkTemplateFunKindVars i
  = [ mkKiVar (mk_fkv_name u ('k' : 'f' : show u))
    | u <- [0..(i-1)]
    ]

-- mkTemplateTyConKind :: Int -> Kind -> Kind
-- mkTemplateTyConKind arity res_kind
--   = let kind_vars = mkTemplateKindVars arity
--         kinds = KiVarKi <$> kind_vars
--         tc_kind = foldr (FunKd FKF_K_K) res_kind kinds
--     in tc_kind

mkTemplateTyConKindFromRes :: HasPass p pass => Int -> MonoKind p -> Kind p
mkTemplateTyConKindFromRes arity res_kind
  = let kind_vars = mkTemplateKindVars arity
        kinds = mkKiVarKis kind_vars
        constraints = (flip (KiPredApp LTEQKi) res_kind) <$> kinds
        full_kind_no_constraints = foldr (FunKi FKF_K_K) res_kind kinds
        full_kind = foldr (FunKi FKF_C_K) full_kind_no_constraints constraints
        res_kind_var = case getKiVar_maybe res_kind of
                         Just var -> [var]
                         _ -> []
        q_full_kind = foldr ForAllKi (Mono full_kind) (kind_vars ++ res_kind_var)
    in pprTrace "mkTemplateTyConKindFromRes" (ppr q_full_kind) q_full_kind

mkTemplateTyConKind :: HasPass p pass => Int -> Kind p
mkTemplateTyConKind arity
  = let res_kind = mkKiVarKi $ mkKiVar (mk_kv_name arity ('k' : show arity))
    in mkTemplateTyConKindFromRes arity res_kind

-- TODO: do KiCoVars need their own version of 'mkAlphaKiVarUnique'/'mkFunKiVarUnique'?
mk_kv_name :: Int -> String -> Name
mk_kv_name u s = mkInternalName (mkAlphaKiVarUnique u)
                                (mkKiVarOccFS (mkFastString s))
                                noSrcSpan

mk_fkv_name :: Int -> String -> Name
mk_fkv_name u s = mkInternalName (mkFunKiVarUnique u)
                                 (mkKiVarOccFS (mkFastString s))
                                 noSrcSpan

mk_tv_name :: Int -> String -> Name
mk_tv_name u s = mkInternalName (mkAlphaTyVarUnique u)
                                (mkTyVarOccFS (mkFastString s))
                                noSrcSpan

mkTemplateTyVarsFrom :: Int -> [MonoKind p] -> [TyVar p]
mkTemplateTyVarsFrom i kinds
  = [ mkTyVar name kind
    | (kind, index) <- zip kinds [0..(i-1)]
    , let ch_ord = index + ord 'a'
          name_str | ch_ord <= ord 'z' = [chr ch_ord]
                   | otherwise = 't':show index
          name = mk_tv_name (index + i + 1) name_str
    ]

mkTemplateTyVars :: [MonoKind p] -> [TyVar p]
mkTemplateTyVars kinds = mkTemplateTyVarsFrom (length kinds) kinds

mkTemplateKiCoVarsFrom :: Int -> [MonoKind p] -> [KiCoVar p]
mkTemplateKiCoVarsFrom i kinds
  = [ mkCoVar name kind
    | (kind, index) <- zip kinds [0..(i-1)]
    , let name_str = "kco" ++ show index
          name = mk_kv_name (index + i + 1) name_str
    ]

mkTemplateKiCoVars :: [MonoKind p] -> [KiCoVar p]
mkTemplateKiCoVars kinds = mkTemplateKiCoVarsFrom (length kinds) kinds

-- mkTemplateTyConBindersFrom :: Int -> [Kind] -> [TyConBinder]
-- mkTemplateTyConBindersFrom i kinds
--   = mkSpecifiedTyConBinders (mkTemplateTyVarsFrom i kinds)

-- mkTemplateTyConBinders :: [Kind] -> [TyConBinder]
-- mkTemplateTyConBinders kds = mkTemplateTyConBindersFrom (length kds) kds

-- mkTemplateTyConBindersKind :: Int -> ([TyConBinder], Kind, Kind)
-- mkTemplateTyConBindersKind arity
--   = let (kind_vars, res_kind_var) = mkTemplateKindVars arity
--         kinds = KiVarKi <$> kind_vars
--         res_kind = KiVarKi res_kind_var
--         tc_binders = mkTemplateTyConBinders kinds
--         tc_kind = foldr (FunKd FKF_K_K) res_kind kinds
--     in (tc_binders, res_kind, tc_kind)

{- *********************************************************************
*                                                                      *
                FunTyCon
*                                                                      *
********************************************************************* -}

-- this stuff seems wrong: "FUN" shouldn't have any constraints?
fUNTyConName :: Name
fUNTyConName = mkPrimTc (fsLit "FUN") fUNTyConKey fUNTyCon

fUNTyCon :: TyCon p
fUNTyCon = mkPrimTyCon fUNTyConName tc_kind 2
  where
    tc_kind = mkTemplateTyConKind 2

unrestrictedFUNTyCon :: TyCon p
unrestrictedFUNTyCon = _mkFUNTyCon (BIKi UKd)

affineFUNTyCon :: TyCon p
affineFUNTyCon = _mkFUNTyCon (BIKi AKd)

linearFUNTyCon :: TyCon p
linearFUNTyCon = _mkFUNTyCon (BIKi LKd)

_mkFUNTyCon :: MonoKind Zk -> TyCon p
_mkFUNTyCon res_kind = mkPrimTyCon fUNTyConName tc_kind 2
  where
    tc_kind = mkTemplateTyConKindFromRes 2 res_kind

{- *********************************************************************
*                                                                      *
                Equality constraints
*                                                                      *
********************************************************************* -}

eqTyConName :: Name
eqTyConName = mkPrimTc (fsLit "~") eqTyConKey eqTyCon

eqTyCon :: TyCon p
eqTyCon = mkPrimTyCon eqTyConName kind 2
  where
    (k1, k2) = case mkTemplateKindVars 2 of
                 [k1, k2] -> (k1, k2)
                 _ -> panic "unreachable"
    -- forall k1. k -> k -> UKd
    kind = ForAllKi k1
           $ ForAllKi k2
           $ Mono
           $ FunKi FKF_K_K (mkKiVarKi k1)
           $ FunKi FKF_K_K (mkKiVarKi k2)
           $ BIKi UKd

{- See note in BuiltIn.Types
{- *********************************************************************
*                                                                      *
                OLD IO
*                                                                      *
********************************************************************* -}

realWorldTyConName :: Name
realWorldTyConName = mkPrimTc (fsLit "RealWorld#") realWorldTyConKey realWorldTyCon

realWorldTyCon :: TyCon p
realWorldTyCon = mkPrimTyCon realWorldTyConName (Mono (BIKi LKd)) 0

-}

{- *********************************************************************
*                                                                      *
              IO
*                                                                      *
********************************************************************* -}

{-
The 'IO' tycon has kind
type IO : ∀ k kf. k -> kf
where 'kf' is the kind of the function 'RealWorld -kf> IORes a' and 'a : k'
-}

ioTyConName :: Name
ioTyConName = mkPrimTc (fsLit "IO") ioTyConKey ioTyCon

ioTyCon :: TyCon p
ioTyCon
  = mkPrimTyCon ioTyConName kind arity
  where
    arity = 1

    (kva, kvb) = case mkTemplateKindVars 2 of
                   [k1, k2] -> (k1, k2)
                   _ -> panic "unreachable"

    kind = ForAllKi kva $
           ForAllKi kvb $
           Mono $ FunKi FKF_K_K (mkKiVarKi kva) (mkKiVarKi kvb)

{- *********************************************************************
*                                                                      *
              OverLits
*                                                                      *
********************************************************************* -}

first2 :: (a, b, c) -> (a, b)
first2 (a, b, _) = (a, b)

fromIntegerKiConName :: Name
fromIntegerKiConName = mkPrimKc (fsLit "FromInteger") fromIntegerKiConKey (first2 fromIntegerKiCon)

fromIntegerRowName :: Name
fromIntegerRowName = mkPrimRow (fsLit "FromInteger") (fsLit "fromInteger") fromIntegerRowKey

fromIntegerKiCon :: ([KiVar p], KiCon p, Name)
fromIntegerKiCon =
  let kv = mkTemplateKindVar

      row_ty = FunTy (BIKi UKd)
               (TyConApp integerTyCon [Embed (BIKi UKd)])
               (LocalTyRow selfName (mkKiVarKi kv) Nothing) -- should be 'KiConApp fromIntegerKiCon'?

      sig = RowTySig fromIntegerRowName row_ty

      con = KiCon (Just fromIntegerKiConName) (mkKiVarKi kv) [sig]

  in ([kv], con, fromIntegerRowName)

integerTyConName :: Name
integerTyConName = mkPrimTc (fsLit "Integer") integerTyConKey integerTyCon

integerTyCon :: TyCon p
integerTyCon = mkPrimTyCon integerTyConName kind arity
  where
    arity = 0

    kv = mkTemplateKindVar
    kind = ForAllKi kv $ Mono $ mkKiVarKi kv
