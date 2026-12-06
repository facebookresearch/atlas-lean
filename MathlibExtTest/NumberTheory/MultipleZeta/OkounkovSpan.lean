/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan

/-! # Tests for the Okounkov spanning theorem -/

open PowerSeries

namespace MetaMathlibExt

private theorem binomial_inverse (k : ℕ) :
    ((1 - X : ℚ⟦X⟧) ^ (k + 1))⁻¹ = mk fun n => (Nat.choose (k + n) k : ℚ) := by
  rw [inv_eq_iff_mul_eq_one (by simp)]
  exact mk_add_choose_mul_one_sub_pow_eq_one ℚ k

-- Only indices 1 and 2 can contribute. At index 1 the inverse contributes its linear term
-- at degree two, and at index 2 only the leading numerator term contributes.
private theorem low_coefficients (k : ℕ) (c : ℚ) :
    let Q : Polynomial ℚ := Polynomial.X + Polynomial.C c * Polynomial.X ^ 2
    coeff 1 (qMZV [(k + 1, Q)]) = 1 ∧ coeff 2 (qMZV [(k + 1, Q)]) = (k : ℚ) + c + 2 := by
  have hI : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by decide
  dsimp only
  constructor
  all_goals
    rw [coeff_qMZV_eq_coeff_partial _ (by simp [Polynomial.coeff_zero_eq_eval_zero])
      (M := 3) (by decide), qMZVPartial_cons, hI]
    simp only [qMZVPartial_nil, mul_one, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      pow_one, add_mul, mul_assoc, ← pow_mul, map_add, PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, coeff_C_mul]
    norm_num [binomial_inverse, coeff_X_pow_mul', coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      Nat.choose_succ_self_right]
  ring

private theorem coeff_okounkov_singleton {k : ℕ} {Q : Polynomial ℚ} (hk : 2 ≤ k)
    (hQ : okounkovPoly k = Q) (h0 : Q.coeff 0 = 0) (N : ℕ) :
    coeff N (okounkovQMZV [k]) = coeff N (qMZV [(k, Q)]) := by
  rw [coeff_okounkovQMZV_eq_coeff_partial [k] (by simpa using hk) (Nat.lt_succ_self N),
    coeff_qMZV_eq_coeff_partial [(k, Q)] (by simpa using h0) (Nat.lt_succ_self N),
    List.map_cons, List.map_nil, hQ]

private theorem coeff_okounkov_two (N : ℕ) :
    coeff N (okounkovQMZV [2]) = coeff N (qMZV [(2, Polynomial.X)]) :=
  coeff_okounkov_singleton (by decide) okounkovPoly_two_three.1 (by simp) N

private theorem coeff_okounkov_three (N : ℕ) :
    coeff N (okounkovQMZV [3]) = coeff N (qMZV [(3, Polynomial.X * (1 + Polynomial.X))]) :=
  coeff_okounkov_singleton (by decide) okounkovPoly_two_three.2
    (by simp [Polynomial.coeff_zero_eq_eval_zero]) N

-- The coefficients in degrees one and two of the two generators are (1, 3) and (1, 5).
-- These independently reproduce (1, 4) for the general letter (3, X) by averaging.
example :
    (coeff 1 (qMZV [(3, Polynomial.X)]), coeff 2 (qMZV [(3, Polynomial.X)])) = (1, 4) ∧
    (coeff 1 (okounkovQMZV [2]), coeff 2 (okounkovQMZV [2])) = (1, 3) ∧
    (coeff 1 (okounkovQMZV [3]), coeff 2 (okounkovQMZV [3])) = (1, 5) := by
  obtain ⟨h₁, h₂⟩ := low_coefficients 2 0
  obtain ⟨h₃, h₄⟩ := low_coefficients 1 0
  obtain ⟨h₅, h₆⟩ := low_coefficients 2 1
  simp only [coeff_okounkov_two, coeff_okounkov_three]
  rw [show (Polynomial.X : Polynomial ℚ) * (1 + Polynomial.X) =
      Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 by simp; ring]
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩

-- At each index m, clearing one unit denominator gives the exact change of basis;
-- comparing coefficients of the finite sums proves the whole-series identity.
example : (2 : ℚ) • qMZV [(3, Polynomial.X)] = okounkovQMZV [2] + okounkovQMZV [3] := by
  ext N
  rw [map_smul, map_add, coeff_okounkov_two, coeff_okounkov_three]
  rw [coeff_qMZV_eq_coeff_partial [(3, Polynomial.X)] (by simp) (Nat.lt_succ_self N),
    coeff_qMZV_eq_coeff_partial [(2, Polynomial.X)] (by simp) (Nat.lt_succ_self N),
    coeff_qMZV_eq_coeff_partial [(3, Polynomial.X * (1 + Polynomial.X))]
      (by simp [Polynomial.coeff_zero_eq_eval_zero]) (Nat.lt_succ_self N)]
  rw [← map_smul, ← map_add]
  congr 1
  simp only [qMZVPartial_cons, qMZVPartial_nil, mul_one, Polynomial.aeval_X, map_mul,
    map_add, map_one, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 : m ≠ 0 := (Finset.mem_Ioo.mp hm).1.ne'
  have hu := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm0])
  simp only [Algebra.smul_def, map_ofNat]
  linear_combination ((X : ℚ⟦X⟧) ^ m * ((1 - X ^ m)⁻¹) ^ 2) * hu

example : okounkovQMZV [] = 1 := okounkovQMZV_nil

-- Verify the generator conditions directly, not by rewriting with the spanning theorem.
example : okounkovQMZV [2] ∈ qMZVSpaceCirc 1 := by
  have h : okounkovQMZV [2] = qMZV [(2, Polynomial.X)] := by
    ext N
    exact coeff_okounkov_two N
  rw [h]
  exact qMZV_mem_qMZVSpaceCirc 1 _ (by simp)

example : okounkovQMZV [2, 3] ∈ qMZVSpaceCirc 1 := by
  rw [qMZVSpaceCirc_one_eq_span_okounkovQMZV]
  exact Submodule.subset_span ⟨[2, 3], by decide, rfl⟩

end MetaMathlibExt
