/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.FejerRiesz
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FejerRieszTest
open Polynomial Complex Finset Metric
open scoped ComplexOrder ComplexConjugate

-- T(z) = 2-z-z⁻¹ has a boundary zero, but the nonzero factor has no open-disk zero.
example : ∃ q : ℂ[X], q.natDegree ≤ 1 ∧ q.eval 1 = 0 ∧ ‖q.eval (-1)‖ ^ 2 = 4 ∧
    ∀ z : ℂ, ‖z‖ < 1 → q.eval z ≠ 0 := by
  let c : Fin 3 → ℂ := ![-1, 2, -1]
  let T (z : ℂ) := ∑ j : Fin 3, c j * z ^ ((j.val : ℤ) - 1)
  have val (z : ℂ) : T z = 2 - z - z⁻¹ := by
    simp [T, c, Fin.sum_univ_succ]; ring
  have pos (u : Circle) : 0 ≤ T u := by
    have e := Complex.mul_conj' (1 - (u : ℂ))
    rw [map_sub, map_one, ← inv_eq_conj u.norm_coe] at e
    have id : (‖1 - (u : ℂ)‖ : ℂ) ^ 2 = T u := by
      rw [← e, val]; field_simp [u.coe_ne_zero]; ring
    rw [← id, ← Complex.ofReal_pow]; exact_mod_cast sq_nonneg ‖1 - (u : ℂ)‖
  obtain ⟨q, deg, fact, free⟩ := fejer_riesz_outer 1 c pos
  have one := fact (1 : Circle); change T 1 = _ at one
  have neg := fact (-1 : Circle); change T (-1) = _ at neg
  rw [val] at one neg
  have root : q.eval 1 = 0 := by
    have h : ((‖q.eval 1‖ : ℂ) ^ 2) = 0 := by norm_num at one; exact one.symm
    simpa using h
  have four : ‖q.eval (-1)‖ ^ 2 = 4 := by exact_mod_cast (by norm_num at neg ⊢; exact neg.symm :
    ((‖q.eval (-1)‖ ^ 2 : ℝ) : ℂ) = 4)
  refine ⟨q, deg, root, four, free.resolve_left ?_⟩; rintro rfl; norm_num at four

-- The zero symbol is the genuine exception: a degree-zero factor for it must be zero.
example : ∃ q : ℂ[X], q.natDegree ≤ 0 ∧ q = 0 := by
  let c : Fin (2 * 0 + 1) → ℂ := fun _ ↦ 0
  obtain ⟨q, deg, h, _⟩ := fejer_riesz_outer 0 c (by simp [c])
  refine ⟨q, deg, ?_⟩; have e := eq_C_of_natDegree_le_zero deg
  have h₁ := h (1 : Circle); simp only [c, zero_mul, sum_const_zero] at h₁
  rw [e] at h₁ ⊢; simp at h₁; simpa using h₁.symm

-- The obvious factor 2z−1 has an interior zero at 1/2. The outer factor must avoid that zero.
example : ∃ q : ℂ[X], q.natDegree ≤ 1 ∧ q.eval (1 / 2) ≠ 0 ∧
    ∀ z : Circle, ‖q.eval (z : ℂ)‖ ^ 2 = ‖2 * (z : ℂ) - 1‖ ^ 2 := by
  let c : Fin 3 → ℂ := ![-2, 5, -2]
  let T (z : ℂ) := ∑ j : Fin 3, c j * z ^ ((j.val : ℤ) - 1)
  have symbol (z : Circle) : T z = ((‖2 * (z : ℂ) - 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_mul, map_one,
      ← Complex.inv_eq_conj z.norm_coe]; simp [T, c, Fin.sum_univ_succ]
    norm_num only [map_ofNat]; field_simp [z.coe_ne_zero]; ring
  obtain ⟨q, deg, fact, free⟩ := fejer_riesz_outer 1 c (fun z ↦ by
    change 0 ≤ T z; rw [symbol]; exact_mod_cast sq_nonneg ‖2 * (z : ℂ) - 1‖)
  have same (z : Circle) : ‖q.eval (z : ℂ)‖ ^ 2 = ‖2 * (z : ℂ) - 1‖ ^ 2 := by
    apply Complex.ofReal_injective; exact (fact z).symm.trans (symbol z)
  have ne : q ≠ 0 := by rintro rfl; have h := same 1; norm_num at h
  exact ⟨q, deg, free.resolve_left ne _ (by norm_num [norm_div]), same⟩

end FejerRieszTest
