module CSlash.CsToCore.Match.Literal where

import Prelude hiding ((<>))

import CSlash.Platform

-- import {-# SOURCE #-} GHC.HsToCore.Match ( match )
-- import {-# SOURCE #-} GHC.HsToCore.Expr  ( dsExpr, dsSyntaxExpr )

import CSlash.CsToCore.Errors.Types
import CSlash.CsToCore.Monad
import CSlash.CsToCore.Utils
import CSlash.CsToCore.Binds

import CSlash.Cs

import CSlash.Tc.Utils.TcType

import CSlash.Core
import CSlash.Core.Make
import CSlash.Core.TyCon
import CSlash.Core.Reduction ( TyReduction(..) )
import CSlash.Core.DataCon
import CSlash.Core.Type
import CSlash.Core.Kind

import CSlash.Types.Name
import CSlash.Types.Literal
import CSlash.Types.SrcLoc

import CSlash.Builtin.Names
import CSlash.Builtin.Types
import CSlash.Builtin.Types.Prim

import CSlash.Types.Var.Id
import CSlash.Types.SourceText

import CSlash.Driver.DynFlags

import CSlash.Utils.Outputable as Outputable
import CSlash.Utils.Panic
-- import CSlash.Utils.Unique (sameUnique)

import CSlash.Data.FastString
--- import qualified CSlash.Data.List.NonEmpty as NEL

import Control.Monad
import Data.Int
import Data.List.NonEmpty (NonEmpty(..))
import Data.Word
import GHC.Real ( Ratio(..), numerator, denominator )

{- *********************************************************************
*                                                                      *
                Desugaring literals
*                                                                      *
********************************************************************* -}

dsOverLit :: CsOverLit Zk -> DsM CoreExpr
dsOverLit OverLit{ ol_val = val, ol_ext = OverLitP nm ty } = do
  Type ty <- dsType ty -- Need to do this here since dsType is in DsM (avoids needing another in CoreM)
  let env = mkRowSigEnv (typeMonoKind ty)
      doc = text "dsOverLit" $$ (ppr ty <> dot <> ppr nm <+> ppr val)
  return $ case val of
    CsIntegral (IL { il_value = i }) -> 
      mkCoreApp doc (RowProj (ty, row_ty) (nameOccName nm)) (Lit $ LitInteger i)
      where row_ty = case lookupRowEnv env nm of
                       Just (RowTySig _ ty) -> ty
                       _ -> panic "dsOverLit fail"
    _ -> panic "dsOverLit"

{- *********************************************************************
*                                                                      *
                 Warnings about overflowed literals
*                                                                      *
********************************************************************* -}

warnAboutOverflowedOverLit :: CsOverLit Zk -> DsM ()
warnAboutOverflowedOverLit csOverLit = do
  dflags <- getDynFlags
  panic "warnAboutOverflowerdLiterals dflags $ getIntegralLit csOverLit"

warnAboutOverflowedLit :: CsLit Zk -> DsM ()
warnAboutOverflowedLit csLit = do
  dflags <- getDynFlags
  panic "warnAboutOverflowedLiterals"

{- *********************************************************************
*                                                                      *
                Tidying lit pats
*                                                                      *
********************************************************************* -}

tidyLitPat :: CsLit Zk -> Pat Zk
tidyLitPat = panic "tidyLitPat"

{- *********************************************************************
*                                                                      *
                Pattern matching on LitPat
*                                                                      *
********************************************************************* -}

matchLiterals
  :: NonEmpty (Id Zk)
  -> Type Zk
  -> NonEmpty (NonEmpty EquationInfoNE)
  -> DsM (MatchResult CoreExpr)
matchLiterals (var :| vars) ty sub_groups = panic "matchLiterals"

{- *********************************************************************
*                                                                      *
                Pattern matching on NPat
*                                                                      *
********************************************************************** -}

matchNPats :: NonEmpty (Id Zk) -> Type Zk -> NonEmpty EquationInfoNE -> DsM (MatchResult CoreExpr)
matchNPats (var :| vars) ty (eqn1 :| eqns) = panic "matchNPats"
