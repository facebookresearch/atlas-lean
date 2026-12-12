/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.EulerPoincare
import Mathlib.Algebra.Homology.Double
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Euler characteristic of a complex with torsion homology -/

open CategoryTheory Limits Module HomologicalComplex

-- The two terms have rank one, although multiplication by three has a nontrivial cokernel.
example :
    let R := ModuleCat.of ℤ ℤ
    let f : R ⟶ R := (3 : ℤ) • 𝟙 R
    let K := double f (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    K.homologyEulerChar = 0 := by
  intro R f K
  have hr : (ComplexShape.down ℕ).Rel 1 0 := rfl
  have hi : (1 : ℕ) ≠ 0 := by decide
  have hz (i : ℕ) (h : 1 < i) : IsZero (K.X i) := isZero_double_X f hr i (by omega) (by omega)
  have : ∀ i, Module.Finite ℤ (K.X i) := by
    intro i
    match i with
    | 0 => exact Module.Finite.equiv (doubleXIso₁ f hr hi).symm.toLinearEquiv
    | 1 => exact Module.Finite.equiv (doubleXIso₀ f hr).symm.toLinearEquiv
    | n + 2 =>
      have := ModuleCat.isZero_iff_subsingleton.mp (hz (n + 2) (by omega))
      infer_instance
  rw [← ChainComplex.eulerChar_eq_homologyEulerChar_of_bounded K 1 hz]
  have hs : GradedObject.finrankSupport K.X ⊆ Finset.range 2 := by
    apply (GradedObject.finrankSupport_subset_iff _ _).mpr
    intro i hi
    have := ModuleCat.isZero_iff_subsingleton.mp (hz i (by simpa using hi))
    exact finrank_zero_of_subsingleton
  have h0 : finrank ℤ (K.X 0) = 1 := (doubleXIso₁ f hr hi).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self ℤ)
  have h1 : finrank ℤ (K.X 1) = 1 := (doubleXIso₀ f hr).toLinearEquiv.finrank_eq.trans
    (Module.finrank_self ℤ)
  rw [K.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ hs]
  simp [Finset.sum_range_succ, ComplexShape.χ, h0, h1]
