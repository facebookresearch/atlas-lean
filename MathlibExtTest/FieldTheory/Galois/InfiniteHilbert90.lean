/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Galois.InfiniteHilbert90

#check @groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant

-- Over a finite Galois extension every cocycle is locally constant, so the infinite version
-- recovers Mathlib's finite Hilbert 90.
example {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L] [FiniteDimensional K L]
    (f : Gal(L/K) → Lˣ) (hf : groupCohomology.IsMulCocycle₁ f) :
    groupCohomology.IsMulCoboundary₁ f :=
  groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant f hf
    (IsLocallyConstant.of_discrete f)
