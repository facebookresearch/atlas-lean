/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Basic
import MathlibExt.LinearAlgebra.Dual.Commute

namespace MathlibExtTest.LinearAlgebra.Dual.Commute

open Module

-- Recover the source's finite-dimensional complex statement, in its original orientation.
example {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (S T : End ℂ V) :
    Commute S T ↔ Commute S.dualMap T.dualMap :=
  (LinearMap.commute_dualMap_iff S T).symm

-- Testing against every functional detects commutation even without a dimension bound.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S T : End K V)
    (h : ∀ (f : Dual K V) (x : V), f (S (T x)) = f (T (S x))) : Commute S T := by
  apply (LinearMap.commute_dualMap_iff S T).mp
  exact LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ (h f x).symm

end MathlibExtTest.LinearAlgebra.Dual.Commute
