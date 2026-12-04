module CSlash.Core.Folder where

import CSlash.Cs.Pass

import {-# SOURCE #-} CSlash.Core.Rep
import {-# SOURCE #-} CSlash.Cs.Expr (CsExpr)
import {-# SOURCE #-} CSlash.Tc.Types.Evidence (CsWrapper)
-- import CSlash.Core.Type
import CSlash.Core.Kind (nonDetFoldRowEnv)
import {-# SOURCE #-} CSlash.Core (CoreExpr)

import CSlash.Types.Var

import CSlash.Utils.Misc (HasDebugCallStack)

data CoreFolder p env a = CoreFolder
  { cf_ty_view :: Type p -> Maybe (Type p)
  , cf_fa_kv :: env -> KiVar p -> env
  , cf_fa_kcv :: env -> KiCoVar p -> env
  , cf_fa_tv :: env -> TyVar p -> ForAllFlag -> env
  , cf_lam_kv :: env -> KiVar p -> env
  , cf_lam_tv :: env -> TyVar p -> env
  , cf_kv :: env -> KiVar p -> a
  , cf_kcv :: env -> KiCoVar p -> a
  , cf_tv :: env -> TyVar p -> a
  , cf_tcv :: env -> TyCoVar p -> a
  , cf_thole :: env -> TypeCoercionHole -> a
  , cf_khole :: env -> KindCoercionHole -> a
  , cf_set_val_row :: env -> Either (CsExpr Tc, CsWrapper Tc) (CsExpr Zk, CsWrapper Zk) -> a
  , cf_set_val_row_zk :: env -> CoreExpr -> a
  }

foldCore
  :: (HasDebugCallStack, Monoid a)
  => CoreFolder p env a
  -> env
  -> ( Type p -> a, [Type p] -> a
     , TypeCoercion p -> a, [TypeCoercion p] -> a
     , MonoKind p -> a, [MonoKind p] -> a
     , Kind p -> a, [Kind p] -> a
     , KindCoercion p -> a, [KindCoercion p] -> a )
