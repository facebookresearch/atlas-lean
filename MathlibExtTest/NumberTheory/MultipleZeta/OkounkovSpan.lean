/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.WellKnown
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

-- The coefficients in degrees one and two of the two generators are (1, 3) and (1, 5).
-- These independently reproduce (1, 4) for the general letter (3, X) by averaging.
example :
    (coeff 1 (qMZV [(3, Polynomial.X)]), coeff 2 (qMZV [(3, Polynomial.X)])) = (1, 4) ∧
    (coeff 1 (okounkovQMZV [2]), coeff 2 (okounkovQMZV [2])) = (1, 3) ∧
    (coeff 1 (okounkovQMZV [3]), coeff 2 (okounkovQMZV [3])) = (1, 5) := by
  obtain ⟨h₁, h₂⟩ := low_coefficients 2 0
  obtain ⟨h₃, h₄⟩ := low_coefficients 1 0
  obtain ⟨h₅, h₆⟩ := low_coefficients 2 1
  simp only [okounkovQMZV_eq_qMZV, List.map_cons, List.map_nil, okounkovPoly_two_three.1,
    okounkovPoly_two_three.2]
  rw [show (Polynomial.X : Polynomial ℚ) * (1 + Polynomial.X) =
      Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 by simp; ring]
  norm_num at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩

example : okounkovQMZV [] = 1 := by
  rw [okounkovQMZV_eq_qMZV, List.map_nil, qMZV_nil]

example : okounkovQMZV [2, 3] ∈ qMZVSpaceCirc 1 := by
  rw [qMZVSpaceCirc_one_eq_span_okounkovQMZV]
  exact Submodule.subset_span ⟨[2, 3], by decide, rfl⟩

end MetaMathlibExt
