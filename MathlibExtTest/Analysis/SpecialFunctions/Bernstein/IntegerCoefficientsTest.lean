/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Bernstein.IntegerCoefficients
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Integer Bernstein polynomials

The basis expansion reproduces the identity function in every positive degree. This supplies
both uniform convergence hypotheses of the endpoint theorem at order two. Two evaluations pin
down the degree-zero and negative-rounding conventions.
-/

open Filter Polynomial Set
open scoped BigOperators Topology

namespace IntegerBernsteinTest

private lemma integerBernstein_id {n : ℕ} (hn : 0 < n) :
    integerBernstein n (fun x : ℝ => x) = X := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hfloor (k : ℕ) : (⌊(k : ℝ) / n * (n.choose k : ℝ)⌋ : ℝ) =
      (k : ℝ) / n * (n.choose k : ℝ) := by
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hchoose : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
      rw [div_mul_eq_mul_div, mul_comm _ ((m + 1).choose (k + 1) : ℝ), hchoose,
        mul_div_cancel_left₀ _ hnR]
      exact_mod_cast Int.floor_intCast (m.choose k : ℤ)
  calc
    integerBernstein n (fun x : ℝ => x) =
        ∑ k ∈ Finset.range (n + 1), C ((n : ℝ)⁻¹) * (k • bernsteinPolynomial ℝ n k) := by
      rw [integerBernstein_eq_sum_bernstein]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : (n.choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Finset.mem_range_succ_iff.mp hk)).ne'
      rw [hfloor, mul_div_cancel_right₀ _ hk', nsmul_eq_mul, ← mul_assoc,
        ← C_eq_natCast, ← C_mul, div_eq_inv_mul]
    _ = X := by
      rw [← Finset.mul_sum, bernsteinPolynomial.sum_smul, nsmul_eq_mul,
        ← mul_assoc, ← C_eq_natCast, ← C_mul, inv_mul_cancel₀ hnR, map_one, one_mul]

private theorem id_endpoint_conditions :
    (iteratedDerivWithin 2 (fun x : ℝ => x) (Icc 0 1) 0 = 0 ∧
      iteratedDerivWithin 2 (fun x : ℝ => x) (Icc 0 1) 1 = 0) ∧
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (0 + (1 : ℝ) / n * derivWithin (fun x : ℝ => x) (Icc 0 1) 0 ≤ (1 : ℝ) / n) ∧
      (1 - (1 - ((n - 1 : ℕ) : ℝ) / n) * derivWithin (fun x : ℝ => x) (Icc 0 1) 1 ≤
        ((n - 1 : ℕ) : ℝ) / n) := by
  let j := Icc (0 : ℝ) 1
  have hId : ∀ᶠ n : ℕ in atTop, integerBernstein n (fun x : ℝ => x) = X :=
    (eventually_ge_atTop 1).mono fun _ hn => integerBernstein_id hn
  have hfun : TendstoUniformlyOn
      (fun n x => (integerBernstein n (fun t : ℝ => t)).eval x) (fun x : ℝ => x) atTop j := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hId] with n hn x _
    simpa only [hn, eval_X, dist_self] using hε
  have hderiv : TendstoUniformlyOn
      (fun n x => (derivative^[2] (integerBernstein n (fun t : ℝ => t))).eval x)
      (iteratedDerivWithin 2 (fun x : ℝ => x) j) atTop j := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hId] with n hn x hx
    have hj : UniqueDiffOn ℝ j := uniqueDiffOn_Icc zero_lt_one
    rw [hn, iteratedDerivWithin_fun_id hx hj]
    simpa [Function.iterate_succ_apply'] using hε
  have hsmooth : ContDiffOn ℝ 2 (fun x : ℝ => x) j := contDiff_id.contDiffOn
  obtain ⟨hvanish, n₀, _, hn₀, hgrid⟩ :=
    integerBernstein_simultaneous_necessary 2 (by decide) (fun x : ℝ => x) hsmooth hfun hderiv
  refine ⟨hvanish 2 le_rfl le_rfl, n₀, hn₀, fun n hn => ?_⟩
  have hleft := (hgrid n hn).1 1 le_rfl (by decide)
  have hright := (hgrid n hn).2 (n - 1) (Nat.sub_le_sub_left (by decide : 1 ≤ 2) n)
    (Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) (hn₀.trans hn)) Nat.zero_lt_one)
  exact ⟨by simpa only [Nat.cast_one] using hleft, hright⟩

private theorem degree_zero_eval :
    (integerBernstein 0 (fun x : ℝ => x + 5 / 4)).eval 2 = 1 := by
  norm_num [integerBernstein, Finset.sum_range_succ, Int.floor_eq_iff]

private theorem negative_floor_eval :
    (integerBernstein 2 (fun _ : ℝ => -1 / 4)).eval (1 / 2) = -3 / 4 := by
  norm_num [integerBernstein, Finset.sum_range_succ, Nat.choose, Int.floor_eq_iff]

-- At degree two the constant `3 / 4` function gives `X (1 - X)`; the floored middle
-- coefficient is one, and the endpoint coefficients vanish.
private theorem degree_two_three_quarters :
    integerBernstein 2 (fun _ : ℝ => 3 / 4) = X * (1 - X) := by
  norm_num [integerBernstein, Finset.sum_range_succ, Int.floor_eq_iff]

-- At degree zero the constant `-1 / 2` function floors to `-1`, not to `0`.
private theorem degree_zero_negative_half :
    integerBernstein 0 (fun _ : ℝ => -1 / 2) = -1 := by
  norm_num [integerBernstein, Int.floor_eq_iff]

end IntegerBernsteinTest
