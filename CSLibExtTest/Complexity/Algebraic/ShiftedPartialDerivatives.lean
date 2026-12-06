/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.ShiftedPartialDerivatives
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Cslib.Complexity.Algebraic

open MvPolynomial

private theorem dim_zero_zero {F : Type*} [Field F] {n : ℕ} (f : MvPolynomial (Fin n) F) :
    shiftedPartialsDim 0 0 f = Module.finrank F (Submodule.span F {f}) := by
  have h : {p | ∃ (a : Fin n →₀ ℕ) (l : List (Fin n)), a.degree = 0 ∧ l.length = 0 ∧
      monomial a 1 * l.foldr (fun i q => pderiv i q) f = p} = {f} := by
    ext p
    simp [Finsupp.degree_eq_zero_iff, eq_comm (a := f)]
  rw [shiftedPartialsDim_eq_finrank_span_lists, h]

example : shiftedPartialsDim 0 0 (0 : MvPolynomial (Fin 2) ℚ) = 0 := by
  rw [dim_zero_zero, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]

example : shiftedPartialsDim 0 0 (1 : MvPolynomial (Fin 0) ℚ) = 1 := by
  rw [dim_zero_zero, finrank_span_singleton one_ne_zero]

-- Two independent generators: the degree-one shifts of the only nonzero first partial, `1`.
private theorem dim_X_shift_one : shiftedPartialsDim 1 1 (X 0 : MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [shiftedPartialsDim_eq_finrank_span_lists]
  suffices hs : Submodule.span ℚ
      {p | ∃ (a : Fin 2 →₀ ℕ) (l : List (Fin 2)), a.degree = 1 ∧ l.length = 1 ∧
        monomial a 1 * l.foldr (fun i q => pderiv i q) (X 0) = p} =
      Submodule.span ℚ (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) by
    rw [hs, finrank_span_eq_card (linearIndependent_X (Fin 2) ℚ), Fintype.card_fin]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a, l, ha, hl, rfl⟩
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
    by_cases hi : i = 0
    · subst i
      have ha' : a ∈ Set.range (fun i : Fin 2 => Finsupp.single i 1) := by
        rwa [Finsupp.range_single_one]
      obtain ⟨j, rfl⟩ := ha'
      simpa [X] using Submodule.subset_span (Set.mem_range_self (f := X) j)
    · simp [pderiv_X_of_ne (Ne.symm hi)]
  · rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨Finsupp.single j 1, [0], Finsupp.degree_single .., rfl, by simp [X]⟩

-- Over the field of two elements the ordinary first derivative of `X₀²` is zero.
example : shiftedPartialsDim 1 0 ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 0 := by
  rw [shiftedPartialsDim_eq_finrank_span_lists]
  rw [show Submodule.span (ZMod 2) _ = ⊥ from by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨a, l, ha, hl, rfl⟩
    obtain rfl := (Finsupp.degree_eq_zero_iff a).mp ha
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
    have hi : i = 0 := Subsingleton.elim ..
    subst i
    have h₂ : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    change _ ∈ (⊥ : Submodule (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)))
    simp only [List.foldr_cons, List.foldr_nil, pow_two, pderiv_mul, pderiv_X_self, one_mul,
      mul_one, ← two_mul, h₂, zero_mul, mul_zero, Submodule.zero_mem]]
  exact finrank_bot _ _

-- Independent cancellation check for subadditivity at zero order and zero shift.
example : shiftedPartialsDim 0 0 ((1 : MvPolynomial (Fin 1) ℚ) + (-1)) <
    shiftedPartialsDim 0 0 (1 : MvPolynomial (Fin 1) ℚ) +
      shiftedPartialsDim 0 0 (-1 : MvPolynomial (Fin 1) ℚ) := by
  rw [add_neg_cancel, dim_zero_zero, Submodule.span_zero_singleton, finrank_bot]
  rw [dim_zero_zero, dim_zero_zero, finrank_span_singleton one_ne_zero,
    finrank_span_singleton (neg_ne_zero.mpr one_ne_zero)]
  decide

-- The independent computation attains the homogeneous bound for `n = 2`, `d = k = ℓ = 1`.
example : shiftedPartialsDim 1 1 (X 0 : MvPolynomial (Fin 2) ℚ) =
    (2 + 1 + 1 - 1 - 1).choose (2 - 1) := by
  rw [dim_X_shift_one]
  decide

example : shiftedPartialsDim 1 1 (X 0 : MvPolynomial (Fin 2) ℚ) ≤
    (2 + 1 + 1 - 1 - 1).choose (2 - 1) :=
  shiftedPartialsDim_le_choose (isHomogeneous_X ℚ 0) 1 1

-- Independently compute the zero span for order two on `X₀`: the first partial is `1`,
-- so the second partial vanishes before any degree-one shift is applied.
example : shiftedPartialsDim 2 1 (X 0 : MvPolynomial (Fin 1) ℚ) = 0 := by
  rw [shiftedPartialsDim_eq_finrank_span_lists]
  rw [show Submodule.span ℚ _ = ⊥ from by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    rintro _ ⟨a, l, _, hl, rfl⟩
    cases l with
    | nil => simp at hl
    | cons i tail =>
      have htail : tail.length = 1 := by simpa using hl
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp htail
      have hj : j = 0 := Subsingleton.elim ..
      subst j
      change _ ∈ (⊥ : Submodule ℚ (MvPolynomial (Fin 1) ℚ))
      simp only [List.foldr_cons, List.foldr_nil, pderiv_X_self, pderiv_one,
        mul_zero, Submodule.zero_mem]]
  exact finrank_bot _ _

-- Client check at a homogeneous input and a derivative order above its degree.
example : shiftedPartialsDim 2 1 (X 0 : MvPolynomial (Fin 1) ℚ) = 0 :=
  shiftedPartialsDim_eq_zero_of_degree_lt (isHomogeneous_X ℚ 0) (by decide) 1

end Cslib.Complexity.Algebraic
