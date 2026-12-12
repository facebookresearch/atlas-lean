/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.FinrankHomology

/-!
# Tests for dimensions of homology of complexes of vector spaces
-/

open CategoryTheory

-- `ℚ` is a finitely presentable separator of `ModuleCat ℚ`.
example : IsFinitelyPresentable.{0} (ModuleCat.of ℚ ℚ) := inferInstance

example : IsSeparator (ModuleCat.of ℚ ℚ) := ModuleCat.isSeparator_self ℚ

-- A vector space of dimension `0` is a zero object.
example : Limits.IsZero (ModuleCat.of ℚ (Fin 0 → ℚ)) :=
  ModuleCat.isZero_of_finrank_eq_zero (by simp)

-- The identity is a quasi-isomorphism, so it preserves the dimensions of homology.
example (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    Module.finrank ℚ (C.homology n) = Module.finrank ℚ (C.homology n) :=
  HomologicalComplex.finrank_homology_eq_of_quasiIso (𝟙 C) n

-- Rank–nullity for the `1 × 2` matrix `(1 1)`.
example : (Module.finrank ℚ (LinearMap.ker (Matrix.toLin' !![(1 : ℚ), 1])) : ℤ) =
    2 - (!![(1 : ℚ), 1]).rank := by
  rw [Matrix.finrank_ker_toLin']
  simp
