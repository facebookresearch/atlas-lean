/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Truncation error of discounted sums

For a discount factor `0 ≤ β < 1` and rewards with `|r t| ≤ M`, the discounted value
`∑' t, β ^ t * r t` exists and its `T`-period truncation is within `M * β ^ T / (1 - β)` of it.

## i. Overview

The tail after `T` periods is split off with `Summable.sum_add_tsum_nat_add` and dominated by the
geometric series `M * β ^ T * ∑ β ^ t` (`tsum_of_norm_bounded`, `hasSum_geometric_of_lt_one`).
The bound is attained by constant rewards. Its present-value specialization is in
`Domains.Economics.Finance.DiscountedPresentValue`.

## ii. Main results

* `MathlibExt.DiscountedSum.summable_discounted`
* `MathlibExt.DiscountedSum.abs_discountedValue_sub_truncatedValue_le`

## iii. References

* M. L. Puterman, *Markov Decision Processes*, §6.2.
-/

@[expose] public section

namespace MathlibExt.DiscountedSum

/-- The infinite-horizon discounted value `∑' t, β ^ t * r t` of the reward stream `r`
at discount factor `β`. It is meaningful when the series is summable
(`summable_discounted`); otherwise Lean's `tsum` is `0`. -/
noncomputable def discountedValue (β : ℝ) (r : ℕ → ℝ) : ℝ :=
  ∑' t, β ^ t * r t

/-- The `T`-period truncation `∑ t ∈ range T, β ^ t * r t` of the discounted value. -/
noncomputable def truncatedValue (β : ℝ) (r : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * r t

/-- For `0 ≤ β` and `|x| ≤ M`, the discounted term satisfies `‖β ^ n * x‖ ≤ M * β ^ n`. -/
private lemma norm_pow_mul_le {β M x : ℝ} (hβ0 : 0 ≤ β) (hx : |x| ≤ M) (n : ℕ) :
    ‖β ^ n * x‖ ≤ M * β ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hβ0, mul_comm M (β ^ n)]
  exact mul_le_mul_of_nonneg_left hx (pow_nonneg hβ0 n)

/-- A bounded reward stream has a summable discounted series when `0 ≤ β < 1`. -/
theorem summable_discounted {β M : ℝ} {r : ℕ → ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hr : ∀ t, |r t| ≤ M) : Summable fun t => β ^ t * r t := by
  have hgeo : Summable fun n => β ^ n := summable_geometric_of_lt_one hβ0 hβ1
  have hM : Summable fun n => M * β ^ n := hgeo.mul_left M
  exact Summable.of_norm_bounded hM (fun t => norm_pow_mul_le hβ0 (hr t) t)

/-- **Truncation error bound.** For `0 ≤ β < 1` and `|r t| ≤ M` for all `t`, the error of the
`T`-period truncation is at most `M * β ^ T / (1 - β)`. -/
theorem abs_discountedValue_sub_truncatedValue_le {β M : ℝ} {r : ℕ → ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hr : ∀ t, |r t| ≤ M) (T : ℕ) :
    |discountedValue β r - truncatedValue β r T| ≤ M * β ^ T / (1 - β) := by
  have hsum : Summable fun t => β ^ t * r t := summable_discounted hβ0 hβ1 hr
  have hsplit : (∑ i ∈ Finset.range T, β ^ i * r i) + (∑' i, β ^ (i + T) * r (i + T))
      = ∑' i, β ^ i * r i :=
    Summable.sum_add_tsum_nat_add T hsum
  have hdiff : discountedValue β r - truncatedValue β r T
      = ∑' i, β ^ (i + T) * r (i + T) := by
    unfold discountedValue truncatedValue
    linarith
  rw [hdiff, ← Real.norm_eq_abs]
  have hgeo : HasSum (fun n => β ^ n) (1 - β)⁻¹ := hasSum_geometric_of_lt_one hβ0 hβ1
  have hmul : HasSum (fun i => (M * β ^ T) * β ^ i) ((M * β ^ T) * (1 - β)⁻¹) :=
    HasSum.mul_left (M * β ^ T) hgeo
  have hbound : ‖∑' i, β ^ (i + T) * r (i + T)‖ ≤ (M * β ^ T) * (1 - β)⁻¹ := by
    refine tsum_of_norm_bounded hmul (fun i => ?_)
    calc ‖β ^ (i + T) * r (i + T)‖ ≤ M * β ^ (i + T) := norm_pow_mul_le hβ0 (hr (i + T)) (i + T)
      _ = (M * β ^ T) * β ^ i := by rw [pow_add]; ring
  rw [div_eq_mul_inv]
  exact hbound

end MathlibExt.DiscountedSum
