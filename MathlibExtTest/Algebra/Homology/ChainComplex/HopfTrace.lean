/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.HopfTrace
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.Additive

/-! # Tests of Hopf trace with a nonzero boundary -/

open CategoryTheory Limits HomologicalComplex Module

-- The complex ℚ → ℚ², x ↦ (x,0), has a one-dimensional boundary in degree zero. Multiplication
-- by three has chain traces 6 and 3. The alternating trace on homology is 3.
example :
    let V := ModuleCat.of ℚ ℚ
    let W := ModuleCat.of ℚ (ℚ × ℚ)
    let d : V ⟶ W := ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)
    let K := double d (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
    let f := (3 : ℕ) • 𝟙 K
    LinearMap.trace ℚ _ (homologyMap f 0).hom - LinearMap.trace ℚ _ (homologyMap f 1).hom = 3 := by
  intro V W d K f
  have rel : (ComplexShape.down ℕ).Rel 1 0 := rfl
  have top (n : ℕ) (hn : 1 < n) : IsZero (K.X n) :=
    isZero_double_X d rel n (by omega) (by omega)
  have : ∀ n, FiniteDimensional ℚ (K.X n) := by
    intro n
    match n with
    | 0 => exact Module.Finite.equiv (doubleXIso₁ d rel (by decide)).symm.toLinearEquiv
    | 1 => exact Module.Finite.equiv (doubleXIso₀ d rel).symm.toLinearEquiv
    | n + 2 =>
      have := ModuleCat.isZero_iff_subsingleton.mp (top (n + 2) (by omega))
      infer_instance
  have rank0 : finrank ℚ (K.X 0) = 2 := by
    rw [(doubleXIso₁ d rel (by decide)).toLinearEquiv.finrank_eq]; simp [W]
  have rank1 : finrank ℚ (K.X 1) = 1 :=
    (doubleXIso₀ d rel).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  have trc (n : ℕ) : LinearMap.trace ℚ _ (f.f n).hom = 3 * finrank ℚ (K.X n) := by
    change LinearMap.trace ℚ _ ((3 : ℕ) • (LinearMap.id : K.X n →ₗ[ℚ] K.X n)) = _
    rw [map_nsmul, LinearMap.trace_id]; simp [nsmul_eq_mul]
  have h := ChainComplex.alternating_trace_eq_homology_trace f 1 top
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul,
    zero_add, neg_one_mul, ← sub_eq_add_neg, trc, rank0, rank1] at h
  exact h.symm.trans (by norm_num)
