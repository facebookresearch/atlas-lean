/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import Mathlib.Analysis.Convex.Deriv

/-!
# Utility-improving consumption costs more

For a nondecreasing, smooth, strictly concave utility function on `[0, ∞)`, a discount
factor in `(0, 1)`, and a positive constant consumption level, a bounded nonnegative
stream that differs from the constant and gives at least its discounted utility
has strictly greater discounted cost. The proof sums strict supporting-line
inequalities, using boundedness to establish summability.

## Main results

* `MathlibExt.Economics.UtilityImprovingConsumptionWanted.utilityImprovingConsumption_costs_more`

## References

* D. Mookherjee and D. Ray, "Persistent inequality", Review of Economic
  Studies 70(2):369–393 (2003), https://doi.org/10.1111/1467-937X.00248, typeset
  journal article, Appendix, Lemma 3, used in the proof of Proposition 6.
-/

@[expose] public section

namespace MathlibExt.Economics.UtilityImprovingConsumptionWanted

open MathlibExt.DiscountedSum
open scoped ContDiff

/-- **A utility-improving consumption stream costs more.** Let `u : ℝ → ℝ` be
nondecreasing, smooth (`C∞`), and strictly concave on `[0, ∞)`, let `0 < δ < 1`,
and let constant consumption satisfy `c > 0`. A bounded nonnegative consumption
stream from date `t` that differs from `c` at some date and gives at least the
discounted utility of constant consumption has strictly greater discounted cost.

Dates are natural numbers; the tail is reindexed by `n = s - t`, so its consumption
is `consumption (t + n)` and its discount weight is `δ ^ n`. Both comparisons use
`discountedValue`, the real infinite sum.

Source: D. Mookherjee and D. Ray, "Persistent inequality", Review of Economic
Studies 70(2):369–393 (2003), https://doi.org/10.1111/1467-937X.00248, typeset
journal article, Appendix, Lemma 3, used in the proof of Proposition 6. -/
public theorem utilityImprovingConsumption_costs_more
    (u : ℝ → ℝ) (δ c : ℝ) (consumption : ℕ → ℝ) (t : ℕ)
    (hu_increasing : MonotoneOn u (Set.Ici 0))
    (hu_smooth : ContDiffOn ℝ ∞ u (Set.Ici 0))
    (hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1) (hc_pos : 0 < c)
    (hconsumption_nonneg : ∀ n : ℕ, 0 ≤ consumption (t + n))
    (hconsumption_bounded : ∃ M : ℝ, ∀ n : ℕ, consumption (t + n) ≤ M)
    (hconsumption_differs : ∃ n : ℕ, consumption (t + n) ≠ c)
    (hutility : discountedValue δ (fun _ => u c) ≤
      discountedValue δ (fun n => u (consumption (t + n)))) :
    discountedValue δ (fun _ => c) <
      discountedValue δ (fun n => consumption (t + n))
    := by
  let p := derivWithin u (Set.Ici 0) c
  have hp : 0 ≤ p := hu_increasing.derivWithin_nonneg
  have hd : HasDerivWithinAt u p (Set.Ici 0) c :=
    (hu_smooth.differentiableOn (by simp) c hc_pos.le).hasDerivWithinAt
  have hstrict (x : ℝ) (hx : 0 ≤ x) (hne : x ≠ c) :
      u x < u c + p * (x - c) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hs := hu_strictConcave.lt_slope_of_hasDerivWithinAt hx hc_pos.le hlt hd
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hs
      linarith
    · have hs := hu_strictConcave.slope_lt_of_hasDerivWithinAt hc_pos.le hx hgt hd
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hs
      linarith
  have hweak (x : ℝ) (hx : 0 ≤ x) : u x ≤ u c + p * (x - c) := by
    rcases eq_or_ne x c with rfl | hne
    · simp
    · exact (hstrict x hx hne).le
  obtain ⟨M, hM⟩ := hconsumption_bounded
  have hM0 : 0 ≤ M := (hconsumption_nonneg 0).trans (hM 0)
  have hsumC : Summable fun n => δ ^ n * consumption (t + n) :=
    summable_discounted hδ_pos.le hδ_lt_one
      (fun n => by rw [abs_of_nonneg (hconsumption_nonneg n)]; exact hM n)
  have hsumU : Summable fun n => δ ^ n * u (consumption (t + n)) := by
    apply summable_discounted hδ_pos.le hδ_lt_one (M := |u 0| + |u M|)
    intro n
    have hlo := hu_increasing (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (hconsumption_nonneg n) (hconsumption_nonneg n)
    have hhi := hu_increasing (hconsumption_nonneg n) hM0 (hM n)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (u 0), abs_nonneg (u M)],
      by linarith [le_abs_self (u M), abs_nonneg (u 0)]⟩
  have hgeo : Summable fun n : ℕ => δ ^ n :=
    summable_geometric_of_lt_one hδ_pos.le hδ_lt_one
  have hconstC : Summable fun n : ℕ => δ ^ n * c := hgeo.mul_right c
  have hconstU : Summable fun n : ℕ => δ ^ n * u c := hgeo.mul_right (u c)
  have hline : Summable fun n => δ ^ n * u c + p * (δ ^ n * consumption (t + n) -
      δ ^ n * c) := hconstU.add ((hsumC.sub hconstC).mul_left p)
  obtain ⟨k, hk⟩ := hconsumption_differs
  have hsumlt : (∑' n, δ ^ n * u (consumption (t + n))) <
      ∑' n, (δ ^ n * u c + p * (δ ^ n * consumption (t + n) - δ ^ n * c)) := by
    apply Summable.tsum_lt_tsum (i := k) _ _ hsumU hline
    · intro n
      have h := mul_le_mul_of_nonneg_left (hweak _ (hconsumption_nonneg n))
        (pow_nonneg hδ_pos.le n)
      nlinarith only [h]
    · have h := mul_lt_mul_of_pos_left (hstrict _ (hconsumption_nonneg k) hk)
        (pow_pos hδ_pos k)
      nlinarith only [h]
  rw [hconstU.tsum_add ((hsumC.sub hconstC).mul_left p),
    (hsumC.sub hconstC).tsum_mul_left, hsumC.tsum_sub hconstC] at hsumlt
  change discountedValue δ (fun n => u (consumption (t + n))) <
    discountedValue δ (fun _ => u c) + p *
      (discountedValue δ (fun n => consumption (t + n)) -
        discountedValue δ (fun _ => c)) at hsumlt
  have hpos : 0 < p * (discountedValue δ (fun n => consumption (t + n)) -
      discountedValue δ (fun _ => c)) := by linarith
  exact sub_pos.mp (pos_of_mul_pos_right hpos hp)

end MathlibExt.Economics.UtilityImprovingConsumptionWanted
