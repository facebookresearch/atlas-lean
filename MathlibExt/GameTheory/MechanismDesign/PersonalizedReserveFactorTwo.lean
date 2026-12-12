/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.PersonalizedReserveLower
public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueSupport
import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Monopoly reserves earn half the optimal revenue: arbitrary raw-regular laws

Finitely many bidders have independent value laws `ν i` on `[0, ∞)` that are raw-regular
(`SingleItemPricing.IsRegular`: concave `revenueCurve (ν i)` on `(0, 1]`). Atoms are allowed
(regularity rules out gaps between them), as are unbounded supports and infinite means. The
mechanisms are those of the general class: measurable ex post feasible allocations, integrable
payments, Bayesian incentive compatibility and interim individual rationality in one of three
readings (standard, `…_of_slices`, `…_carrier`; see "Mechanism classes" below).

## Main results

Below, `Rev(p, x) = ∫ ∑ᵢ xᵢ` is the expected revenue of one mechanism `(p, x)` of the class;
each statement bounds that number for every such mechanism (no supremum over mechanisms is
formed).

* `integral_sum_payment_le_two_mul_eagerReserve`: if each bidder's revenue curve attains its
  maximum on `(0, 1]` and `m i` is its largest maximizing quantile, then
  `Rev(p, x) ≤ 2 · Rev(eagerReserve n r)` with `r i = quantilePrice (ν i) (m i)`, the price at
  the largest maximizing quantile. That price is a monopoly price; it need not be the largest
  monopoly price.
* `exists_monopolyReserve_two_mul`, `exists_monopolyReserve_two_mul_of_bounded`: such reserves
  exist whenever every monopoly revenue is attained, in particular for bounded supports; one
  reserve vector serves every mechanism of the standard reading.
* `exists_reserve_two_mul_add` (standard reading), `exists_reserve_two_mul_add_of_slices`,
  `exists_reserve_two_mul_add_carrier`: for every mechanism of the class and every `ε > 0`, some
  reserve vector `r ≥ 0` gives `Rev(p, x) ≤ 2 · Rev(eagerReserve n r) + ε`.
* `integral_sum_payment_le_two_mul_personalizedReserveBenchmark`:
  `Rev(p, x) ≤ 2 · personalizedReserveBenchmark (Measure.pi ν)`, the supremum of eager-reserve
  revenues over reserve vectors `r ≥ 0` (`isLUB_personalizedReserveBenchmark_of_isRegular`). The
  benchmark need not be attained by any reserve vector: the nonattainment test proves this for one
  bidder with a concrete regular law that has no monopoly price. No general nonattainment
  statement is made.

## Relation to Hartline and Roughgarden

Hartline and Roughgarden (EC 2009, pp. 225–234) assume in §2 that each `Fᵢ` has a continuous
density, strictly positive on its support, which is an interval of the nonnegative reals
(discrete distributions appear only in examples), and call `Fᵢ` regular when
`z - 1/hᵢ(z)` is nondecreasing on the support. Theorem 3.7 (§3.2) states that for matroid
environments with independent regular valuations, VCG with the monopoly reserves `rᵢ = φᵢ⁻¹(0)`
is a 2-approximation to the optimal expected revenue; its proof (Lemma 3.10) uses
`φᵢ(vᵢ) ≥ 0 ⟺ vᵢ ≥ rᵢ`, and Example 3.11 shows the factor `2` is tight. The single-item
statements here are **our extension** of the single-item case of Theorem 3.7 to raw-regular laws
with atoms and unbounded supports, and, when no monopoly price exists, to a benchmark/`ε` form.
They are not the paper's theorem.

## Proof

* Upper bound per bidder (`SingleItemPricing.integral_payment_le_virtualRevenue_of_le` or its
  carrier version): `E[xᵢ] ≤ limitAtZero Rᵢ + ∫ Rᵢ'(q) Qᵢ(price q) dq`.
* Lower bound per bidder (`integral_eagerReserve_pay_ge_quantile`):
  `limitAtZero Rᵢ + ∫ Rᵢ'(q) Qᵢ^V(price q) dq ≤ E[payᵢ^V]`.
* Both virtual surpluses are expectations over independent uniform quantiles
  (`integral_weight_mul_interim_eq`), and pointwise
  `∑ gᵢ(uᵢ) pᵢ ≤ ∑ gᵢ(uᵢ) xᵢ^V + receipt^V` (`sum_mul_le_eagerReserve`) for weights with
  `gᵢ ≤ price`, `gᵢ ≥ 0` above the reserve and `gᵢ > 0` only above it
  (`integral_sum_payment_le_two_mul_add_of_virtualBound`).
* With a monopoly quantile, `gᵢ = Rᵢ'`. On an atom the price is constant on a quantile interval
  and the revenue curve is linear there; taking the *largest* maximizing quantile makes the sign
  condition hold, at every interior quantile other than that maximizer, on an atom straddling it
  (`rightSlope_nonneg_of_reserve_le`; at the maximizer itself the right slope can be negative, a
  single quantile that the almost-everywhere conditions ignore). Without a
  monopoly quantile the revenue curve is antitone (`antitoneOn_revenueCurve_of_not_attained`),
  `gᵢ` drops `Rᵢ'` below the sale quantile of a large reserve, and the error vanishes as the
  reserve grows (`exists_reserve_error_lt`).

## References

* J. D. Hartline and T. Roughgarden, "Simple versus optimal mechanisms", *Proceedings of the
  10th ACM Conference on Electronic Commerce (EC 2009)*, pp. 225–234, §2, §3.2 (Theorem 3.7,
  Lemma 3.10, Example 3.11).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope quantileLaw)
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SingleParameter (interimAlloc interimPayment
  truthfulUtility IsIncentiveCompatibleOn)

namespace MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve

/-! ### One bidder: the virtual value at a quantile -/

section Slopes

variable {g : ℝ → ℝ}

/-- For `g` concave on `(0, 1]`, `0 < u < 1` and `u < z ≤ 1`, the chord slope from `u` to `z` is
at most the right slope of `g` at `u`. -/
theorem slope_le_rightSlope (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) {u z : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (huz : u < z) (hz : z ≤ 1) : (g z - g u) / (z - u) ≤ rightSlope g u := by
  have hd := hasDerivWithinAt_rightSlope hg hu
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl u)] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT huz] with y hy
  have h := hg.antitoneOn_slope_gt (x := u) ⟨hu.1, hu.2.le⟩
    (show y ∈ {y ∈ Ioc (0 : ℝ) 1 | u < y} from ⟨⟨hu.1.trans hy.1, hy.2.le.trans hz⟩, hy.1⟩)
    (show z ∈ {y ∈ Ioc (0 : ℝ) 1 | u < y} from ⟨⟨hu.1.trans huz, hz⟩, huz⟩) hy.2.le
  rw [slope_def_field, slope_def_field] at h
  rw [slope_def_field]
  exact h

/-- For `g` concave on `(0, 1]`, `0 < u < 1` and `0 < w < u`, the right slope of `g` at `u` is
at most the chord slope from `w` to `u`. -/
theorem rightSlope_le_slope (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) {w u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hw : 0 < w) (hwu : w < u) : rightSlope g u ≤ (g u - g w) / (u - w) := by
  have hd := hasDerivWithinAt_rightSlope hg hu
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl u)] at hd
  refine le_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hu.2] with y hy
  have h := hg.slope_anti_adjacent (x := w) (y := u) (z := y) ⟨hw, hwu.le.trans hu.2.le⟩
    ⟨hu.1.trans hy.1, hy.2.le⟩ hwu hy.1
  rw [slope_def_field]
  exact h

end Slopes

section Bidder

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The virtual value is at most the value.** For a regular probability law on `[0, ∞)` and
`0 < u < 1`, the right slope of the revenue curve at `u` is at most `quantilePrice μ u`. -/
theorem rightSlope_le_quantilePrice (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : rightSlope (revenueCurve μ) u ≤ quantilePrice μ u := by
  set R := revenueCurve μ
  have hlim : Tendsto (fun w : ℝ => R u / (u - w)) (𝓝[>] 0) (𝓝 (R u / (u - 0))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id)
      (by rw [sub_zero]; exact hu.1.ne')
  have hle : rightSlope R u ≤ R u / (u - 0) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hu.1] with w hw
    have h1 := rightSlope_le_slope hreg hu hw.1 hw.2
    have hRw : 0 ≤ R w := revenueCurve_nonneg_of_mem h0 ⟨hw.1, hw.2.le.trans hu.2.le⟩
    have huw : 0 < u - w := by linarith [hw.2]
    have : (R u - R w) / (u - w) ≤ R u / (u - w) :=
      div_le_div_of_nonneg_right (by linarith) huw.le
    linarith
  rw [sub_zero] at hle
  have hR : R u / u = quantilePrice μ u := by
    change u * quantilePrice μ u / u = quantilePrice μ u
    field_simp [hu.1.ne']
  rwa [hR] at hle

variable {m : ℝ}

omit [IsProbabilityMeasure μ] in
/-- For a regular law and a maximizing quantile `m ∈ (0, 1]` of its revenue curve, the right slope
is nonnegative at every `u ∈ (0, 1)` with `u < m`. -/
theorem rightSlope_nonneg_of_lt_max (hreg : IsRegular μ) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hum : u < m) : 0 ≤ rightSlope (revenueCurve μ) u := by
  have h := slope_le_rightSlope hreg hu hum hm.2
  have : 0 ≤ (revenueCurve μ m - revenueCurve μ u) / (m - u) :=
    div_nonneg (by linarith [hmax u ⟨hu.1, hu.2.le⟩]) (by linarith)
  linarith

omit [IsProbabilityMeasure μ] in
/-- For a regular law and a maximizing quantile `m ∈ (0, 1]` of its revenue curve, the right slope
is nonpositive at every `u ∈ (0, 1)` with `m < u`. -/
theorem rightSlope_nonpos_of_max_lt (hreg : IsRegular μ) (hm : m ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hmu : m < u) : rightSlope (revenueCurve μ) u ≤ 0 := by
  have h := rightSlope_le_slope hreg hu hm.1 hmu
  have : (revenueCurve μ u - revenueCurve μ m) / (u - m) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [hmax u ⟨hu.1, hu.2.le⟩]) (by linarith)
  linarith

/-- **Sign condition.** Let `m ∈ (0, 1]` be the largest maximizing quantile of a regular revenue
curve and take the reserve `quantilePrice μ m`. At every `u ∈ (0, 1)` with `u ≠ m` whose price
reaches the reserve (`quantilePrice μ m ≤ quantilePrice μ u`), the right slope is nonnegative.
The exclusion `u ≠ m` is needed: for the triangular law with top value `1` and scale `1`, the
revenue curve is `min(q, 1 - q)`, its largest maximizer is `1/2`, the price there equals the
reserve, and the right slope there is `-1`. The factor-two proof uses this condition only almost
everywhere, so the single quantile `m` does not matter there. -/
theorem rightSlope_nonneg_of_reserve_le (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    (hm : m ∈ Ioc (0 : ℝ) 1) (hmax : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m)
    (hstrict : ∀ q ∈ Ioc (0 : ℝ) 1, m < q → revenueCurve μ q < revenueCurve μ m) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hum : u ≠ m) (hr : quantilePrice μ m ≤ quantilePrice μ u) :
    0 ≤ rightSlope (revenueCurve μ) u := by
  rcases lt_or_gt_of_ne hum with h | h
  · exact rightSlope_nonneg_of_lt_max hreg hm hmax hu h
  · exfalso
    have hanti := antitoneOn_quantilePrice h0 hm ⟨hu.1, hu.2.le⟩ h.le
    have heq : quantilePrice μ u = quantilePrice μ m := le_antisymm hanti hr
    have hc : 0 ≤ quantilePrice μ m := quantilePrice_nonneg h0 hm.1 hm.2
    have hlt := hstrict u ⟨hu.1, hu.2.le⟩ h
    rw [revenueCurve, revenueCurve, heq] at hlt
    nlinarith

/-- **Positivity condition.** Let `m ∈ (0, 1]` be a maximizing quantile of a regular revenue curve.
At every `u ∈ (0, 1)` with `u ≠ m` and a positive right slope, the price reaches the reserve:
`quantilePrice μ m ≤ quantilePrice μ u`. -/
theorem reserve_le_of_rightSlope_pos (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    (hm : m ∈ Ioc (0 : ℝ) 1) (hmax : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hum : u ≠ m) (hpos : 0 < rightSlope (revenueCurve μ) u) :
    quantilePrice μ m ≤ quantilePrice μ u := by
  rcases lt_or_gt_of_ne hum with h | h
  · exact antitoneOn_quantilePrice h0 ⟨hu.1, hu.2.le⟩ hm h.le
  · exact absurd (rightSlope_nonpos_of_max_lt hreg hm hmax hu h) (not_le.mpr hpos)

/-- The revenue curve of a regular probability law on `[0, ∞)` is continuous within `(0, 1]` at
every point of `(0, 1]`. -/
theorem continuousWithinAt_revenueCurve (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : ContinuousWithinAt (revenueCurve μ) (Ioc 0 1) q := by
  rcases eq_or_lt_of_le hq.2 with h | h
  · subst h
    have h1 : ContinuousWithinAt (revenueCurve μ) (Iio 1) 1 := tendsto_revenueCurve_one h0
    exact (continuousWithinAt_Iio_iff_Iic.mp h1).mono fun x hx => hx.2
  · exact ((continuousOn_revenueCurve_Ioo hreg).continuousAt
      (Ioo_mem_nhds hq.1 h)).continuousWithinAt

/-- **A largest maximizing quantile exists** when a regular revenue curve attains its supremum on
`(0, 1]`: some `m ∈ (0, 1]` maximizes it there and every larger quantile in `(0, 1]` earns
strictly less. -/
theorem exists_largest_maximizer (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {m₀ : ℝ}
    (hm₀ : m₀ ∈ Ioc (0 : ℝ) 1) (hmax₀ : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m₀) :
    ∃ m ∈ Ioc (0 : ℝ) 1, (∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m) ∧
      ∀ q ∈ Ioc (0 : ℝ) 1, m < q → revenueCurve μ q < revenueCurve μ m := by
  set S := {q ∈ Ioc (0 : ℝ) 1 | revenueCurve μ q = revenueCurve μ m₀} with hS
  have hne : S.Nonempty := ⟨m₀, hm₀, rfl⟩
  have hbdd : BddAbove S := ⟨1, fun q hq => hq.1.2⟩
  set m := sSup S with hmdef
  have hm₀m : m₀ ≤ m := le_csSup hbdd ⟨hm₀, rfl⟩
  have hm1 : m ≤ 1 := csSup_le hne fun q hq => hq.1.2
  have hm : m ∈ Ioc (0 : ℝ) 1 := ⟨hm₀.1.trans_le hm₀m, hm1⟩
  have hcl : m ∈ closure S := csSup_mem_closure hne hbdd
  have hc : ContinuousWithinAt (revenueCurve μ) S m :=
    (continuousWithinAt_revenueCurve h0 hreg hm).mono fun q hq => hq.1
  have himg := hc.mem_closure_image hcl
  have hsub : revenueCurve μ '' S ⊆ {revenueCurve μ m₀} := by
    rintro _ ⟨q, hq, rfl⟩; exact hq.2
  have hRm : revenueCurve μ m = revenueCurve μ m₀ := by
    have := closure_mono hsub himg
    rwa [closure_singleton, mem_singleton_iff] at this
  refine ⟨m, hm, fun q hq => hRm ▸ hmax₀ q hq, fun q hq hmq => ?_⟩
  rw [hRm]
  refine lt_of_le_of_ne (hmax₀ q hq) fun heq => ?_
  have : q ≤ m := le_csSup hbdd ⟨hq, heq⟩
  linarith

/-- **Bounded support: the supremum is attained.** For a probability law `μ` supported on
`[0, ∞)` (`μ (Iio 0) = 0`) with a regular revenue curve, if no price above `B` sells
(`acceptProb μ p = 0` for `p > B`), the revenue curve has a maximizing quantile in `(0, 1]`. -/
theorem exists_maximizer_of_bounded (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {B : ℝ}
    (hB : ∀ p, B < p → acceptProb μ p = 0) :
    ∃ m₀ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m₀ := by
  set B' := max B 0 + 1 with hB'
  have hBB' : B < B' := by linarith [le_max_left B 0]
  have hB'0 : 0 < B' := by linarith [le_max_right B 0]
  have hR_le : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ q * B' := by
    intro q hq
    have hp : quantilePrice μ q ≤ B' :=
      quantilePrice_le_of_acceptProb_lt h0 hq.2 (by rw [hB B' hBB']; exact hq.1)
    rw [revenueCurve]
    exact mul_le_mul_of_nonneg_left hp hq.1.le
  by_cases hpos : ∃ q₁ ∈ Ioc (0 : ℝ) 1, 0 < revenueCurve μ q₁
  · obtain ⟨q₁, hq₁, hc⟩ := hpos
    set c := revenueCurve μ q₁
    set δ := c / (2 * B') with hδ
    have hδ0 : 0 < δ := by positivity
    have hcq : c ≤ q₁ * B' := hR_le q₁ hq₁
    have hδq : δ ≤ q₁ := by
      rw [hδ, div_le_iff₀ (by positivity)]; nlinarith
    have hδ1 : δ ≤ 1 := hδq.trans hq₁.2
    have hcont : ContinuousOn (revenueCurve μ) (Icc δ 1) := fun q hq =>
      (continuousWithinAt_revenueCurve h0 hreg ⟨hδ0.trans_le hq.1, hq.2⟩).mono
        fun x hx => ⟨hδ0.trans_le hx.1, hx.2⟩
    obtain ⟨m₀, hm₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hδ1) hcont
    refine ⟨m₀, ⟨hδ0.trans_le hm₀.1, hm₀.2⟩, fun q hq => ?_⟩
    rcases le_or_gt δ q with h | h
    · exact hmax ⟨h, hq.2⟩
    · have h1 : revenueCurve μ q ≤ q * B' := hR_le q hq
      have h2 : q * B' < δ * B' := mul_lt_mul_of_pos_right h hB'0
      have h3 : δ * B' = c / 2 := by rw [hδ]; field_simp
      have h4 : c ≤ revenueCurve μ m₀ := hmax ⟨hδq, hq₁.2⟩
      linarith
  · push Not at hpos
    exact ⟨1, ⟨one_pos, le_rfl⟩, fun q hq =>
      (hpos q hq).trans (revenueCurve_nonneg_of_mem h0 ⟨one_pos, le_rfl⟩)⟩

/-- **The price at a maximizing quantile is a monopoly price.** For a probability law `μ` supported
on `[0, ∞)` (`μ (Iio 0) = 0`), if `m ∈ (0, 1]` maximizes the revenue curve on `(0, 1]`, then
`p * acceptProb μ p ≤ quantilePrice μ m * acceptProb μ (quantilePrice μ m)` for every price `p`.
This holds for every maximizing quantile, not only the largest. -/
theorem mul_acceptProb_le_quantilePrice_max (h0 : μ (Iio 0) = 0) {m : ℝ}
    (hm : m ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m) (p : ℝ) :
    p * acceptProb μ p ≤ quantilePrice μ m * acceptProb μ (quantilePrice μ m) := by
  have hpm0 : 0 ≤ quantilePrice μ m := quantilePrice_nonneg h0 hm.1 hm.2
  have hrhs : revenueCurve μ m ≤ quantilePrice μ m * acceptProb μ (quantilePrice μ m) := by
    rw [revenueCurve, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_acceptProb_quantilePrice h0 hm.2) hpm0
  rcases eq_or_lt_of_le (acceptProb_nonneg (μ := μ) p) with h | h
  · rw [← h, mul_zero]; exact mul_nonneg hpm0 (acceptProb_nonneg _)
  · exact (mul_acceptProb_le_revenueCurve.trans
      (hmax _ ⟨h, acceptProb_le_one p⟩)).trans hrhs

/-- **Without a monopoly quantile the revenue curve is antitone.** If a regular revenue curve does
not attain its supremum on `(0, 1]`, it is antitone on `(0, 1]`. -/
theorem antitoneOn_revenueCurve_of_not_attained (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    (hna : ¬ ∃ m₀ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ m₀) :
    AntitoneOn (revenueCurve μ) (Ioc 0 1) := by
  intro q hq q' hq' hqq'
  by_contra hlt
  push Not at hlt
  have hq1 : q ≤ 1 := hq.2
  have hcont : ContinuousOn (revenueCurve μ) (Icc q 1) := fun x hx =>
    (continuousWithinAt_revenueCurve h0 hreg ⟨hq.1.trans_le hx.1, hx.2⟩).mono
      fun y hy => ⟨hq.1.trans_le hy.1, hy.2⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hq1) hcont
  have hq'm : revenueCurve μ q' ≤ revenueCurve μ m := hmax ⟨hqq', hq'.2⟩
  have hqm : q < m := by
    rcases eq_or_lt_of_le hm.1 with h | h
    · rw [← h] at hq'm; linarith
    · exact h
  refine hna ⟨m, ⟨hq.1.trans_le hm.1, hm.2⟩, fun w hw => ?_⟩
  rcases le_or_gt q w with hwq | hwq
  · exact hmax ⟨hwq, hw.2⟩
  · by_contra hwm
    push Not at hwm
    set a := (m - q) / (m - w)
    set b := (q - w) / (m - w)
    have hmw : 0 < m - w := by linarith
    have ha : 0 < a := div_pos (by linarith) hmw
    have hb : 0 ≤ b := div_nonneg (by linarith) hmw.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hpt : a • w + b • m = q := by
      simp only [smul_eq_mul, a, b]; field_simp; ring
    have hc := hreg.2 hw ⟨hq.1.trans_le hm.1, hm.2⟩ ha.le hb hab
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have h1 : a * revenueCurve μ m < a * revenueCurve μ w := mul_lt_mul_of_pos_left hwm ha
    have h2 : a * revenueCurve μ m + b * revenueCurve μ m = revenueCurve μ m := by
      rw [← add_mul, hab, one_mul]
    linarith

omit [IsProbabilityMeasure μ] in
/-- If a regular revenue curve is antitone on `(0, 1]`, its right slope is nonpositive at every
`u ∈ (0, 1)`. -/
theorem rightSlope_nonpos_of_antitoneOn (hreg : IsRegular μ)
    (hanti : AntitoneOn (revenueCurve μ) (Ioc 0 1)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    rightSlope (revenueCurve μ) u ≤ 0 := by
  have h := rightSlope_le_slope hreg hu (half_pos hu.1) (half_lt_self hu.1)
  have h2 : revenueCurve μ u ≤ revenueCurve μ (u / 2) :=
    hanti ⟨half_pos hu.1, (half_lt_self hu.1).le.trans hu.2.le⟩ ⟨hu.1, hu.2.le⟩
      (half_lt_self hu.1).le
  have : (revenueCurve μ u - revenueCurve μ (u / 2)) / (u - u / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hu.1])
  linarith

/-- **High reserves forgo little virtual surplus.** For a regular probability law on `[0, ∞)` and
`ε > 0` there is `K₁` such that every reserve `K ≥ K₁` gives
`-∫_0^{acceptProb μ K} rightSlope (revenueCurve μ) < ε`. -/
theorem exists_reserve_error_lt (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁, ∀ K, K₁ ≤ K →
      -(∫ q in (0 : ℝ)..acceptProb μ K, rightSlope (revenueCurve μ) q) < ε := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of_mem h0 hx
  have hc := (continuousOn_primitive_rightSlope hreg hnn) 0 ⟨le_rfl, zero_le_one⟩
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδc⟩ := hc ε hε
  obtain ⟨B, hB⟩ := bddAbove_setOf_le_acceptProb (μ := μ) hδ
  refine ⟨B + 1, fun K hK => ?_⟩
  have hlt : acceptProb μ K < δ := by
    by_contra h
    push Not at h
    have := hB (show K ∈ {v | δ ≤ acceptProb μ v} from h)
    linarith
  have hmem : acceptProb μ K ∈ Icc (0 : ℝ) 1 := ⟨acceptProb_nonneg K, acceptProb_le_one K⟩
  have := hδc hmem (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hmem.1]; exact hlt)
  rw [Real.dist_eq, intervalIntegral.integral_same, sub_zero] at this
  linarith [neg_abs_le (∫ q in (0 : ℝ)..acceptProb μ K, rightSlope (revenueCurve μ) q)]

end Bidder

/-! ### Quantile space

Quantiles are uniform on `(0, 1]`: the existing law `RevenueCurveLaw.quantileLaw`, defined as
Lebesgue measure restricted to `Ioc 0 1`, with its probability instance. No second law is
introduced. `quantileLaw` agrees, as a measure, with `SingleItemPricing.unitUniform` (the
restriction to `Ico 0 1`) because the two sets differ only by the Lebesgue-null endpoints; those
two are not definitionally equal. -/

section Quantile

variable {n : ℕ}

/-- Composing coordinatewise maps with `Function.update` updates the composed profile. -/
theorem update_comp {f : Fin n → ℝ → ℝ} (u : Fin n → ℝ) (i : Fin n) (q : ℝ) :
    (fun j => f j (Function.update u i q j)) = Function.update (fun j => f j (u j)) i (f i q) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

variable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]

omit [∀ i, IsProbabilityMeasure (ν i)] in
/-- **Quantile transport.** Let each `f j` be measurable, with `Measure.pi ν` the image of the
product of copies of `quantileLaw` under `u ↦ (f j (u j))ⱼ`. Let `h` be measurable with
`|h t| ≤ 1` everywhere, and let the weight `w` be integrable for `quantileLaw`.
Then `∫ w(q) · (∫ h(t with coordinate i set to f i q) d(Measure.pi ν)) dq` over `q ∈ (0, 1]`
equals `∫ w(uᵢ) · h((f j (u j))ⱼ)` over independent uniform quantiles `u`. -/
theorem integral_weight_mul_interim_eq {f : Fin n → ℝ → ℝ} (hfm : ∀ j, Measurable (f j))
    (hμ : Measure.pi ν = (Measure.pi fun _ : Fin n => quantileLaw).map fun u j => f j (u j))
    {h : (Fin n → ℝ) → ℝ} (hhm : Measurable h) (hh1 : ∀ t, |h t| ≤ 1) {w : ℝ → ℝ}
    (hw : Integrable w quantileLaw) (i : Fin n) :
    ∫ q, w q * (∫ t, h (Function.update t i (f i q)) ∂(Measure.pi ν)) ∂quantileLaw =
      ∫ u, w (u i) * h (fun j => f j (u j)) ∂(Measure.pi fun _ : Fin n => quantileLaw) := by
  set Lam := Measure.pi fun _ : Fin n => quantileLaw with hLam
  set F : (Fin n → ℝ) → Fin n → ℝ := fun u j => f j (u j) with hF
  have hFm : Measurable F := Measurable.of_eval fun j => (hfm j).comp (measurable_pi_apply j)
  have hmp := SingleParameter.measurePreserving_update_pi (fun _ : Fin n => quantileLaw) i
  set G : (Fin n → ℝ) → ℝ := fun u => w (u i) * h (F u) with hG
  have hbound : ∀ a b, ‖w a * h b‖ ≤ ‖w a‖ := fun a b => by
    rw [norm_mul]
    have : ‖h b‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hh1 b
    calc ‖w a‖ * ‖h b‖ ≤ ‖w a‖ * 1 := by gcongr
      _ = ‖w a‖ := mul_one _
  have hwi : Integrable (fun u : Fin n → ℝ => w (u i)) Lam :=
    (measurePreserving_eval (fun _ : Fin n => quantileLaw) i).integrable_comp_of_integrable hw
  have hGi : Integrable G Lam :=
    hwi.mono (hwi.aestronglyMeasurable.mul (hhm.comp hFm).aestronglyMeasurable)
      (ae_of_all _ fun u => hbound _ _)
  -- the joint integrand
  set K : (Fin n → ℝ) × ℝ → ℝ := fun p => w p.2 * h (Function.update (F p.1) i (f i p.2))
    with hK
  have hKeq : (fun p : (Fin n → ℝ) × ℝ => G (Function.update p.1 i p.2)) = K := by
    funext p
    simp only [hG, hK, Function.update_self]
    rw [show F (Function.update p.1 i p.2) = Function.update (F p.1) i (f i p.2) from
      update_comp (f := f) p.1 i p.2]
  have hKi : Integrable K (Lam.prod quantileLaw) := by
    rw [← hKeq]; exact hmp.integrable_comp_of_integrable hGi
  -- integrate out
  have h1 : ∫ u, G u ∂Lam = ∫ p, K p ∂(Lam.prod quantileLaw) := by
    rw [← hKeq]
    have e : ∫ u, G u ∂Lam = ∫ u, G u ∂((Lam.prod quantileLaw).map
        (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2)) := by rw [hLam, hmp.map_eq]
    rw [e, integral_map hmp.measurable.aemeasurable
      (by rw [hLam, hmp.map_eq]; exact hGi.aestronglyMeasurable)]
  rw [h1, integral_prod_symm _ hKi]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  simp only [hK]
  rw [integral_const_mul]
  congr 1
  rw [hμ, integral_map hFm.aemeasurable]
  exact (hhm.comp (measurable_update_left)).aestronglyMeasurable

end Quantile

/-! ### The combination -/

variable {n : ℕ} [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
/-- Marginalization in the order "own value outside": the case `ι = Fin n` of
`SingleParameter.integral_eq_integral_integral_update`. -/
theorem integral_eq_integral_interim (ν : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (i : Fin n) {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (Measure.pi ν)) :
    ∫ t, g t ∂(Measure.pi ν) =
      ∫ z, (∫ b, g (Function.update b i z) ∂(Measure.pi ν)) ∂(ν i) :=
  SingleParameter.integral_eq_integral_integral_update ν i hg

omit [Nonempty (Fin n)] in
/-- **Per-bidder upper bound, standard reading.** Let bidder `i`'s law `ν i` be a regular
probability law on `[0, ∞)`, let `p` be measurable with values in `[0, 1]`, and let `x · i` be
integrable for `Measure.pi ν`. If the interim rules of bidder `i` are incentive compatible on every
`[0, b]` (all types and reports in `[0, ∞)`) and individually rational at type `0`, then bidder
`i`'s expected payment is at most `limitAtZero (revenueCurve (ν i))` plus
`∫_{(0, 1]} rightSlope (revenueCurve (ν i)) q · interimAlloc … i (quantilePrice (ν i) q) dq`. -/
theorem integral_payment_le_virtualRevenue_interim (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] {i : Fin n} (h0 : ν i (Iio 0) = 0) (hreg : IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx : Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, x t i ∂(Measure.pi ν) ≤ limitAtZero (revenueCurve (ν i)) +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q) := by
  have hQ : ∀ t, 0 ≤ t → interimAlloc (Measure.pi ν) p i t ∈ Icc (0 : ℝ) 1 := by
    intro t _
    have hint : Integrable (fun b => p (Function.update b i t) i) (Measure.pi ν) :=
      Integrable.of_bound ((hpm i).comp measurable_update_left).aestronglyMeasurable 1
        (ae_of_all _ fun b => by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hp (Function.update b i t) i).1,
            (hp (Function.update b i t) i).2])
    refine ⟨integral_nonneg fun b => (hp _ i).1, ?_⟩
    calc interimAlloc (Measure.pi ν) p i t ≤ ∫ _ : Fin n → ℝ, (1 : ℝ) ∂(Measure.pi ν) :=
          integral_mono hint (integrable_const _) fun b => (hp _ i).2
      _ = 1 := by simp
  have hF : Integrable (fun q : (Fin n → ℝ) × ℝ => x (Function.update q.1 i q.2) i)
      ((Measure.pi ν).prod (ν i)) :=
    (SingleParameter.measurePreserving_update_pi ν i).integrable_comp_of_integrable hx
  have hP : Integrable (interimPayment (Measure.pi ν) x i) (ν i) := hF.integral_prod_right
  have hub := integral_payment_le_virtualRevenue_of_le h0 hreg hIC hQ hIR hP
    (M := 1) fun t ht => (hQ t ht).2
  rw [mul_one] at hub
  rw [integral_eq_integral_interim ν i hx]
  exact hub

/-- **Abstract combination.** Let the laws `ν i` be regular probability laws on `[0, ∞)` and take
reserves `0 ≤ r i` with `quantilePrice (ν i) 1 ≤ r i`. Let each weight `g i` be integrable for
`quantileLaw` and satisfy, at `quantileLaw`-almost every quantile `q`:
`rightSlope (R i) q ≤ g i q`; `r i ≤ quantilePrice (ν i) q → 0 ≤ g i q`;
`0 < g i q → r i ≤ quantilePrice (ν i) q`; and `g i q ≤ quantilePrice (ν i) q`.
Let `e i` bound how much `g i` overstates bidder `i`'s virtual surplus in the eager auction
(`he`). For a comparator mechanism `(p, x)` with measurable allocations in `[0, 1]`, total
allocation at most `1`, integrable payments `x · i`, and the per-bidder upper bound `hupper`, its
expected revenue satisfies `∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ∑ᵢ e i`. -/
theorem integral_sum_payment_le_two_mul_add_of_virtualBound (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {r : Fin n → ℝ} (hr0 : 0 ≤ r) (hr1 : ∀ i, quantilePrice (ν i) 1 ≤ r i)
    (g : Fin n → ℝ → ℝ) (hgi : ∀ i, Integrable (g i) quantileLaw)
    (hgR : ∀ i, ∀ᵐ q ∂quantileLaw, rightSlope (revenueCurve (ν i)) q ≤ g i q)
    (hA : ∀ i, ∀ᵐ q ∂quantileLaw, r i ≤ quantilePrice (ν i) q → 0 ≤ g i q)
    (hB : ∀ i, ∀ᵐ q ∂quantileLaw, 0 < g i q → r i ≤ quantilePrice (ν i) q)
    (hC : ∀ i, ∀ᵐ q ∂quantileLaw, g i q ≤ quantilePrice (ν i) q)
    (e : Fin n → ℝ)
    (he : ∀ i, ∫ q in Ioc (0 : ℝ) 1, g i q *
        interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i (quantilePrice (ν i) q) ≤
      (∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i (quantilePrice (ν i) q)) + e i)
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hupper : ∀ i, ∫ t, x t i ∂(Measure.pi ν) ≤ limitAtZero (revenueCurve (ν i)) +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      2 * eagerReserveRevenue (Measure.pi ν) r + ∑ i, e i := by
  set μ := Measure.pi ν with hμdef
  set V := eagerReserve n r with hV
  set R : Fin n → ℝ → ℝ := fun i => revenueCurve (ν i) with hR
  set L : Fin n → ℝ := fun i => limitAtZero (R i) with hL
  have hnn : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, 0 ≤ R i q := fun i q hq =>
    revenueCurve_nonneg_of_mem (h0 i) hq
  have hRint : ∀ i, Integrable (rightSlope (R i)) quantileLaw := fun i =>
    integrableOn_rightSlope (hreg i) (hnn i)
  -- measurable versions of the quantile prices
  have hae : ∀ i, AEMeasurable (quantilePrice (ν i)) quantileLaw := fun i =>
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioc (antitoneOn_quantilePrice (h0 i))
  set f : Fin n → ℝ → ℝ := fun i => (hae i).mk with hfdef
  have hfm : ∀ i, Measurable (f i) := fun i => (hae i).measurable_mk
  have hfeq : ∀ i, quantilePrice (ν i) =ᵐ[quantileLaw] f i := fun i => (hae i).ae_eq_mk
  have hmap : ∀ i, Measure.map (f i) quantileLaw = ν i := fun i => by
    rw [← Measure.map_congr (hfeq i)]; exact map_quantilePrice_restrict_Ioc (h0 i)
  have : ∀ i, SigmaFinite (Measure.map (f i) quantileLaw) := fun i => by rw [hmap i]; infer_instance
  have hμ : μ = (Measure.pi fun _ : Fin n => quantileLaw).map fun u j => f j (u j) := by
    rw [Measure.pi_map_pi (fun i => (hfm i).aemeasurable)]
    simp only [hmap, hμdef]
  set Lam := Measure.pi fun _ : Fin n => quantileLaw with hLam
  set F : (Fin n → ℝ) → Fin n → ℝ := fun u j => f j (u j) with hF
  have hFm : Measurable F := Measurable.of_eval fun j => (hfm j).comp (measurable_pi_apply j)
  have habs_p : ∀ i t, |p t i| ≤ 1 := fun i t => by
    rw [abs_le]; constructor <;> linarith [(hp t i).1, (hp t i).2]
  have habs_V : ∀ i t, |V.alloc t i| ≤ 1 := fun i t => by
    have := eagerReserve_alloc_mem_Icc (r := r) t i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have htrans : ∀ i {w : ℝ → ℝ}, Integrable w quantileLaw → ∀ {h : (Fin n → ℝ) → ℝ}, Measurable h →
      (∀ t, |h t| ≤ 1) →
      ∫ q in Ioc (0 : ℝ) 1, w q * (∫ t, h (Function.update t i (quantilePrice (ν i) q)) ∂μ) =
        ∫ u, w (u i) * h (F u) ∂Lam := by
    intro i w hw h hhm hh1
    rw [← integral_weight_mul_interim_eq ν hfm hμ hhm hh1 hw i]
    refine integral_congr_ae ?_
    filter_upwards [hfeq i] with q hq
    rw [hq]
  -- integrability in quantile space
  have hcomp : ∀ i {w : ℝ → ℝ}, Integrable w quantileLaw →
      Integrable (fun u : Fin n → ℝ => w (u i)) Lam := fun i w hw =>
    (measurePreserving_eval (fun _ : Fin n => quantileLaw) i).integrable_comp_of_integrable hw
  have hprod_int : ∀ i {w : ℝ → ℝ}, Integrable w quantileLaw → ∀ {h : (Fin n → ℝ) → ℝ},
      Measurable h → (∀ t, |h t| ≤ 1) → Integrable (fun u => w (u i) * h (F u)) Lam := by
    intro i w hw h hhm hh1
    refine (hcomp i hw).mono ((hcomp i hw).aestronglyMeasurable.mul
      (hhm.comp hFm).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
    rw [norm_mul]
    have : ‖h (F u)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact hh1 _
    calc ‖w (u i)‖ * ‖h (F u)‖ ≤ ‖w (u i)‖ * 1 := by gcongr
      _ = _ := mul_one _
  -- the quantities
  set U' : Fin n → ℝ := fun i => ∫ u, rightSlope (R i) (u i) * p (F u) i ∂Lam with hU'
  set U : Fin n → ℝ := fun i => ∫ u, g i (u i) * p (F u) i ∂Lam with hU
  set W : Fin n → ℝ := fun i => ∫ u, g i (u i) * V.alloc (F u) i ∂Lam with hW
  set W' : Fin n → ℝ := fun i => ∫ u, rightSlope (R i) (u i) * V.alloc (F u) i ∂Lam with hW'
  have hupper' : ∀ i, ∫ t, x t i ∂μ ≤ L i + U' i := fun i => by
    have h := hupper i
    rw [show (∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q)) = U' i from
      htrans i (hRint i) (h := fun t => p t i) (hpm i) (habs_p i)] at h
    exact h
  have hU'U : ∀ i, U' i ≤ U i := fun i => by
    refine integral_mono_ae (hprod_int i (hRint i) (h := fun t => p t i) (hpm i) (habs_p i))
      (hprod_int i (hgi i) (h := fun t => p t i) (hpm i) (habs_p i)) ?_
    have h1 := hgR i
    have hmp := measurePreserving_eval (fun _ : Fin n => quantileLaw) i
    rw [← hmp.map_eq] at h1
    filter_upwards [ae_of_ae_map hmp.measurable.aemeasurable h1] with u hu
    exact mul_le_mul_of_nonneg_right hu (hp _ i).1
  have hVint : ∀ i, Integrable (fun t => V.pay t i) μ := fun i =>
    integrable_eagerReserve_pay_of_isRegular ν h0 hreg hr0 i
  have hlower : ∀ i, L i + W i ≤ ∫ t, V.pay t i ∂μ + e i := fun i => by
    have h := integral_eagerReserve_pay_ge_quantile hr0 ν (h0 i) (hreg i) (hr1 i) (hVint i)
    have h2 := he i
    have tR := htrans i (hRint i) (h := fun t => V.alloc t i) (measurable_eagerReserve_alloc r i)
      (habs_V i)
    have tg := htrans i (hgi i) (h := fun t => V.alloc t i) (measurable_eagerReserve_alloc r i)
      (habs_V i)
    simp only [interimAlloc] at h h2
    rw [tR] at h h2
    rw [tg] at h2
    change L i + W' i ≤ _ at h
    change W i ≤ W' i + e i at h2
    linarith
  have hpi : ∀ i, Integrable (fun u => g i (u i) * p (F u) i) Lam := fun i =>
    hprod_int i (hgi i) (h := fun t => p t i) (hpm i) (habs_p i)
  have hVi : ∀ i, Integrable (fun u => g i (u i) * V.alloc (F u) i) Lam := fun i =>
    hprod_int i (hgi i) (h := fun t => V.alloc t i) (measurable_eagerReserve_alloc r i) (habs_V i)
  have hrev_int : Integrable (fun t => ∑ i, V.pay t i) μ :=
    integrable_sum_eagerReserve_pay_of_isRegular ν h0 hreg hr0
  have hrevF : ∫ u, ∑ i, V.pay (F u) i ∂Lam = ∫ t, ∑ i, V.pay t i ∂μ := by
    rw [hμ, integral_map hFm.aemeasurable]
    exact (Finset.measurable_sum _ fun i _ => measurable_eagerReserve_pay r i).aestronglyMeasurable
  have hrevF_int : Integrable (fun u => ∑ i, V.pay (F u) i) Lam := by
    have : Integrable (fun t => ∑ i, V.pay t i) (Lam.map F) := by rw [← hμ]; exact hrev_int
    exact (integrable_map_measure this.aestronglyMeasurable hFm.aemeasurable).mp this
  -- the pointwise inequality, almost everywhere in quantile space
  have hgood : ∀ᵐ u ∂Lam, ∀ i, quantilePrice (ν i) (u i) = f i (u i) ∧
      (r i ≤ quantilePrice (ν i) (u i) → 0 ≤ g i (u i)) ∧
      (0 < g i (u i) → r i ≤ quantilePrice (ν i) (u i)) ∧
      g i (u i) ≤ quantilePrice (ν i) (u i) := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ s ∂quantileLaw, quantilePrice (ν i) s = f i s ∧
        (r i ≤ quantilePrice (ν i) s → 0 ≤ g i s) ∧ (0 < g i s → r i ≤ quantilePrice (ν i) s) ∧
        g i s ≤ quantilePrice (ν i) s := by
      filter_upwards [hfeq i, hA i, hB i, hC i] with s h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    have hmp := measurePreserving_eval (fun _ : Fin n => quantileLaw) i
    rw [← hmp.map_eq] at h1
    exact ae_of_ae_map hmp.measurable.aemeasurable h1
  have hpt : (fun u => ∑ i, g i (u i) * p (F u) i) ≤ᵐ[Lam]
      fun u => ∑ i, g i (u i) * V.alloc (F u) i + ∑ i, V.pay (F u) i := by
    filter_upwards [hgood] with u hu
    refine sum_mul_le_eagerReserve hr0 (F u) (fun i => g i (u i)) (fun i => p (F u) i)
      (fun i hi => ?_) (fun i hi => ?_) (fun i => ?_) (fun i => (hp _ i).1) (hfeas _)
    · obtain ⟨hu1, hu2, -, -⟩ := hu i
      change r i ≤ f i (u i) at hi
      rw [← hu1] at hi
      exact hu2 hi
    · obtain ⟨hu1, -, hu3, -⟩ := hu i
      change r i ≤ f i (u i)
      rw [← hu1]
      exact hu3 hi
    · obtain ⟨hu1, -, -, hu4⟩ := hu i
      change g i (u i) ≤ f i (u i)
      rw [← hu1]
      exact hu4
  have hint_pt : ∫ u, ∑ i, g i (u i) * p (F u) i ∂Lam ≤
      ∫ u, (∑ i, g i (u i) * V.alloc (F u) i + ∑ i, V.pay (F u) i) ∂Lam :=
    integral_mono_ae (integrable_finsetSum _ fun i _ => hpi i)
      ((integrable_finsetSum _ fun i _ => hVi i).add hrevF_int) hpt
  rw [integral_add (integrable_finsetSum _ fun i _ => hVi i) hrevF_int,
    integral_finsetSum _ fun i _ => hpi i, integral_finsetSum _ fun i _ => hVi i, hrevF] at hint_pt
  -- assemble
  have hsumx : ∫ t, ∑ i, x t i ∂μ = ∑ i, ∫ t, x t i ∂μ := integral_finsetSum _ fun i _ => hx i
  have hrev : eagerReserveRevenue μ r = ∑ i, ∫ t, V.pay t i ∂μ :=
    integral_finsetSum _ fun i _ => hVint i
  have hrev' : ∫ t, ∑ i, V.pay t i ∂μ = eagerReserveRevenue μ r := rfl
  rw [hrev'] at hint_pt
  have hA' : ∑ i, ∫ t, x t i ∂μ ≤ ∑ i, (L i + U i) :=
    Finset.sum_le_sum fun i _ => (hupper' i).trans (by linarith [hU'U i])
  have hB' : ∑ i, (L i + W i) ≤ ∑ i, (∫ t, V.pay t i ∂μ + e i) :=
    Finset.sum_le_sum fun i _ => hlower i
  rw [Finset.sum_add_distrib] at hA'
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB'
  change ∑ i, U i ≤ ∑ i, W i + eagerReserveRevenue μ r at hint_pt
  rw [hsumx]
  linarith

/-- **Factor two at monopoly quantiles, given per-bidder upper bounds.** Let the laws `ν i` be
regular probability laws on `[0, ∞)`, and let `m i ∈ (0, 1]` be the largest maximizing quantile of
bidder `i`'s revenue curve (`hmax`, `hstrict`). For a mechanism `(p, x)` with measurable allocations
in `[0, 1]`, total allocation at most `1`, integrable payments and the per-bidder upper bound
`∫ xᵢ ≤ Rᵢ(0⁺) + ∫_{(0, 1]} Rᵢ'(q) Pᵢ(quantilePrice (ν i) q) dq`, where `Rᵢ` is bidder `i`'s revenue
curve, `Rᵢ'` its right slope and `Pᵢ` its interim allocation (an assumed inequality; the
incentive-compatible, individually rational variants of this theorem supply it), its expected
revenue is at most `2 · eagerReserveRevenue (Measure.pi ν) r` with
`r i = quantilePrice (ν i) (m i)`, the price at the largest maximizing quantile.

Source version: Hartline and Roughgarden (EC 2009, §3.2, Theorem 3.7) prove that, in matroid
environments with independent regular valuations having continuous densities positive on an
interval support, VCG with monopoly reserves `φᵢ⁻¹(0)` is a 2-approximation to the optimal
expected revenue. This statement is a single-item version for raw-regular laws (concave raw
revenue curve on `(0, 1]`), which allows atoms and unbounded supports; it is not their theorem. -/
theorem integral_sum_payment_le_two_mul_eagerReserve_of_virtualBound (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {m : Fin n → ℝ} (hm : ∀ i, m i ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (ν i) q ≤ revenueCurve (ν i) (m i))
    (hstrict : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, m i < q → revenueCurve (ν i) q < revenueCurve (ν i) (m i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hupper : ∀ i, ∫ t, x t i ∂(Measure.pi ν) ≤ limitAtZero (revenueCurve (ν i)) +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q)) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      2 * eagerReserveRevenue (Measure.pi ν) (fun i => quantilePrice (ν i) (m i)) := by
  have hgood : ∀ i, ∀ᵐ q ∂quantileLaw, q ∈ Ioo (0 : ℝ) 1 ∧ q ≠ m i := fun i => by
    have hne1 : ∀ᵐ s ∂quantileLaw, s ≠ 1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    have hnem : ∀ᵐ s ∂quantileLaw, s ≠ m i := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hnem] with s hs h1 h2
    exact ⟨⟨hs.1, lt_of_le_of_ne hs.2 h1⟩, h2⟩
  have h := integral_sum_payment_le_two_mul_add_of_virtualBound ν h0 hreg
    (r := fun i => quantilePrice (ν i) (m i))
    (fun i => quantilePrice_nonneg (h0 i) (hm i).1 (hm i).2)
    (fun i => antitoneOn_quantilePrice (h0 i) (hm i) ⟨one_pos, le_rfl⟩ (hm i).2)
    (fun i => rightSlope (revenueCurve (ν i)))
    (fun i => integrableOn_rightSlope (hreg i) fun q hq => revenueCurve_nonneg_of_mem (h0 i) hq)
    (fun i => ae_of_all _ fun q => le_rfl)
    (fun i => (hgood i).mono fun q hq hr =>
      rightSlope_nonneg_of_reserve_le (h0 i) (hreg i) (hm i) (hmax i) (hstrict i) hq.1 hq.2 hr)
    (fun i => (hgood i).mono fun q hq hpos =>
      reserve_le_of_rightSlope_pos (h0 i) (hreg i) (hm i) (hmax i) hq.1 hq.2 hpos)
    (fun i => (hgood i).mono fun q hq => rightSlope_le_quantilePrice (h0 i) (hreg i) hq.1)
    0 (fun i => by simp) hpm hp hfeas hx hupper
  simpa using h

/-- **High reserve, error bound.** Let bidder `i`'s law be regular on `[0, ∞)` with nonpositive
right slope at every interior quantile, take reserves `r ≥ 0` and `s = acceptProb (ν i) (r i)`.
Then, against bidder `i`'s interim allocation in the eager auction, the weight
`1[q > s] · Rᵢ'(q)` gives at most the weight `Rᵢ'` plus `-∫_0^s Rᵢ'`. -/
theorem integral_indicator_mul_interimAlloc_le (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] {i : Fin n} (h0 : ν i (Iio 0) = 0) (hreg : IsRegular (ν i))
    (hnp : ∀ q ∈ Ioo (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q ≤ 0) {r : Fin n → ℝ}
    (hr0 : 0 ≤ r) :
    ∫ q in Ioc (0 : ℝ) 1, (Ioi (acceptProb (ν i) (r i))).indicator
        (rightSlope (revenueCurve (ν i))) q *
        interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i (quantilePrice (ν i) q) ≤
      (∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i (quantilePrice (ν i) q)) +
        -(∫ q in (0 : ℝ)..acceptProb (ν i) (r i), rightSlope (revenueCurve (ν i)) q) := by
  set R := revenueCurve (ν i) with hR
  set s := acceptProb (ν i) (r i) with hs
  set Q := interimAlloc (Measure.pi ν) (eagerReserve n r).alloc i with hQ
  have hQeq : ∀ z, Q z = (Measure.pi ν).real {b | z ∈ winSet r b i} := fun z =>
    interimAlloc_eagerReserve ν i z
  have hQ01 : ∀ z, Q z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [hQeq]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hQzero : ∀ z, z < r i → Q z = 0 := by
    intro z hz
    rw [hQeq]
    have : {b : Fin n → ℝ | z ∈ winSet r b i} = ∅ := by
      ext b
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hzb
      have := (reserve_le_eagerThreshold hr0 b i).trans (winSet_subset_Ici hr0 b i hzb)
      linarith
    rw [this]; simp
  have hQmono : Monotone Q := by
    intro z z' hzz'
    rw [hQeq, hQeq]
    exact measureReal_mono fun b hb => mem_winSet_of_le hr0 hb hzz'
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ R x := fun x hx => revenueCurve_nonneg_of_mem h0 hx
  have hRint : Integrable (rightSlope R) quantileLaw := integrableOn_rightSlope hreg hnn
  have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨acceptProb_nonneg _, acceptProb_le_one _⟩
  have hprice_lt : ∀ q ∈ Ioc (0 : ℝ) 1, s < q → quantilePrice (ν i) q < r i := by
    intro q hq hsq
    by_contra h
    push Not at h
    have := (le_quantilePrice_iff h0 hq).mp h
    linarith
  -- the left side vanishes
  have hlhs : ∫ q in Ioc (0 : ℝ) 1, (Ioi s).indicator (rightSlope R) q * Q (quantilePrice (ν i) q)
      = 0 := by
    refine (setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_).trans (integral_zero _ _)
    by_cases hq' : q ∈ Ioi s
    · rw [indicator_of_mem hq', hQzero _ (hprice_lt q hq hq'), mul_zero]
    · rw [indicator_of_notMem hq', zero_mul]
  -- the right side dominates the truncated virtual surplus
  have hQpm : AEStronglyMeasurable (fun q => Q (quantilePrice (ν i) q)) quantileLaw :=
    (hQmono.measurable.comp_aemeasurable
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
        (antitoneOn_quantilePrice h0))).aestronglyMeasurable
  have hprod : Integrable (fun q => rightSlope R q * Q (quantilePrice (ν i) q)) quantileLaw := by
    refine hRint.mono (hRint.aestronglyMeasurable.mul hQpm) (ae_of_all _ fun q => ?_)
    rw [norm_mul]
    have : ‖Q (quantilePrice (ν i) q)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hQ01 _).1]; exact (hQ01 _).2
    calc ‖rightSlope R q‖ * ‖Q (quantilePrice (ν i) q)‖ ≤ ‖rightSlope R q‖ * 1 := by gcongr
      _ = _ := mul_one _
  have hind : Integrable ((Iic s).indicator (rightSlope R)) quantileLaw :=
    hRint.indicator measurableSet_Iic
  have hne1 : ∀ᵐ q ∂quantileLaw, q ≠ 1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hmono : ∫ q, (Iic s).indicator (rightSlope R) q ∂quantileLaw ≤
      ∫ q, rightSlope R q * Q (quantilePrice (ν i) q) ∂quantileLaw := by
    refine integral_mono_ae hind hprod ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with q hq hq1
    have hqo : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩
    by_cases hqs : q ∈ Iic s
    · rw [indicator_of_mem hqs]
      have h1 := hnp q hqo
      have h2 := hQ01 (quantilePrice (ν i) q)
      nlinarith [h2.1, h2.2]
    · rw [indicator_of_notMem hqs, hQzero _ (hprice_lt q hq (not_le.mp hqs)), mul_zero]
  have hint : ∫ q, (Iic s).indicator (rightSlope R) q ∂quantileLaw =
      ∫ q in (0 : ℝ)..s, rightSlope R q := by
    have hset : Ioc (0 : ℝ) 1 ∩ Iic s = Ioc 0 s := by
      ext q
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hs01.2⟩, h2⟩
    rw [quantileLaw, intervalIntegral.integral_of_le hs01.1,
      setIntegral_indicator measurableSet_Iic, hset]
  change ∫ q, (Ioi s).indicator (rightSlope R) q * Q (quantilePrice (ν i) q) ∂quantileLaw ≤
    ∫ q, rightSlope R q * Q (quantilePrice (ν i) q) ∂quantileLaw +
      -(∫ q in (0 : ℝ)..s, rightSlope R q)
  rw [show ∫ q, (Ioi s).indicator (rightSlope R) q * Q (quantilePrice (ν i) q) ∂quantileLaw = 0
    from hlhs]
  linarith

/-- **Approximate reserves, arbitrary raw-regular laws.** Let the laws `ν i` be regular probability
laws on `[0, ∞)` (atoms, unbounded supports and infinite means allowed, no monopoly price
assumed). For this comparator mechanism `(p, x)` (measurable allocations in `[0, 1]`, total
allocation at most `1`, integrable payments, and the assumed per-bidder upper bound `hupper`) and
each `ε > 0`, some `r ≥ 0` gives `∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ε`. The
statement does not expose the coordinates of `r` and asserts no single witness for a supremum over
mechanisms. The proof chooses, for a bidder whose revenue curve attains its supremum, the price at
its largest maximizing quantile, and for the others one common large reserve. -/
theorem exists_reserve_two_mul_add_of_virtualBound (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hupper : ∀ i, ∫ t, x t i ∂(Measure.pi ν) ≤ limitAtZero (revenueCurve (ν i)) +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin n → ℝ, 0 ≤ r ∧
      ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * eagerReserveRevenue (Measure.pi ν) r + ε := by
  classical
  set A : Fin n → Prop := fun i => ∃ m₀ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Ioc (0 : ℝ) 1,
    revenueCurve (ν i) q ≤ revenueCurve (ν i) m₀ with hAdef
  -- monopoly quantiles where they exist
  have hex : ∀ i, A i → ∃ m ∈ Ioc (0 : ℝ) 1, (∀ q ∈ Ioc (0 : ℝ) 1,
      revenueCurve (ν i) q ≤ revenueCurve (ν i) m) ∧
      ∀ q ∈ Ioc (0 : ℝ) 1, m < q → revenueCurve (ν i) q < revenueCurve (ν i) m := fun i hi => by
    obtain ⟨m₀, hm₀, hmax₀⟩ := hi
    exact exists_largest_maximizer (h0 i) (hreg i) hm₀ hmax₀
  choose! m hm hmax hstrict using hex
  have hnp : ∀ i, ¬ A i → ∀ q ∈ Ioo (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q ≤ 0 :=
    fun i hi q hq => rightSlope_nonpos_of_antitoneOn (hreg i)
      (antitoneOn_revenueCurve_of_not_attained (h0 i) (hreg i) hi) hq
  have hRint : ∀ i, Integrable (rightSlope (revenueCurve (ν i))) quantileLaw := fun i =>
    integrableOn_rightSlope (hreg i) fun q hq => revenueCurve_nonneg_of_mem (h0 i) hq
  -- choose a high reserve for the bidders without a monopoly price
  have hεn : 0 < ε / (n + 1) := by positivity
  have hK : ∀ i, ∃ K₁, ∀ K, K₁ ≤ K →
      -(∫ q in (0 : ℝ)..acceptProb (ν i) K, rightSlope (revenueCurve (ν i)) q) < ε / (n + 1) :=
    fun i => exists_reserve_error_lt (h0 i) (hreg i) hεn
  choose K₁ hK₁ using hK
  set K : ℝ := ∑ i, (|K₁ i| + |quantilePrice (ν i) 1|) with hKdef
  have hKi : ∀ i, K₁ i ≤ K ∧ quantilePrice (ν i) 1 ≤ K ∧ 0 ≤ K := by
    intro i
    have hle : |K₁ i| + |quantilePrice (ν i) 1| ≤ K :=
      Finset.single_le_sum (f := fun i => |K₁ i| + |quantilePrice (ν i) 1|)
        (fun j _ => by positivity) (Finset.mem_univ i)
    refine ⟨?_, ?_, ?_⟩
    · linarith [le_abs_self (K₁ i), abs_nonneg (quantilePrice (ν i) 1)]
    · linarith [le_abs_self (quantilePrice (ν i) 1), abs_nonneg (K₁ i)]
    · linarith [abs_nonneg (K₁ i), abs_nonneg (quantilePrice (ν i) 1)]
  set r : Fin n → ℝ := fun i => if A i then quantilePrice (ν i) (m i) else K with hrdef
  have hr0 : 0 ≤ r := fun i => by
    simp only [hrdef]
    split_ifs with h
    · exact quantilePrice_nonneg (h0 i) (hm i h).1 (hm i h).2
    · exact (hKi i).2.2
  have hr1 : ∀ i, quantilePrice (ν i) 1 ≤ r i := fun i => by
    simp only [hrdef]
    split_ifs with h
    · exact antitoneOn_quantilePrice (h0 i) (hm i h) ⟨one_pos, le_rfl⟩ (hm i h).2
    · exact (hKi i).2.1
  set g : Fin n → ℝ → ℝ := fun i => if A i then rightSlope (revenueCurve (ν i))
    else (Ioi (acceptProb (ν i) (r i))).indicator (rightSlope (revenueCurve (ν i))) with hgdef
  set e : Fin n → ℝ := fun i => if A i then 0
    else -(∫ q in (0 : ℝ)..acceptProb (ν i) (r i), rightSlope (revenueCurve (ν i)) q) with hedef
  have hgood : ∀ i, ∀ᵐ q ∂quantileLaw, q ∈ Ioo (0 : ℝ) 1 ∧ (A i → q ≠ m i) := fun i => by
    have hne1 : ∀ᵐ s ∂quantileLaw, s ≠ 1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    have hnem : ∀ᵐ s ∂quantileLaw, s ≠ m i := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hnem] with s hs h1 h2
    exact ⟨⟨hs.1, lt_of_le_of_ne hs.2 h1⟩, fun _ => h2⟩
  have hmain := integral_sum_payment_le_two_mul_add_of_virtualBound ν h0 hreg hr0 hr1 g
    (fun i => by
      simp only [hgdef]; split_ifs
      · exact hRint i
      · exact (hRint i).indicator measurableSet_Ioi)
    (fun i => (hgood i).mono fun q hq => by
      simp only [hgdef]; split_ifs with h
      · exact le_rfl
      · by_cases hqs : q ∈ Ioi (acceptProb (ν i) (r i))
        · rw [indicator_of_mem hqs]
        · rw [indicator_of_notMem hqs]; exact hnp i h q hq.1)
    (fun i => (hgood i).mono fun q hq hrq => by
      simp only [hgdef]
      simp only [hrdef] at hrq
      split_ifs with h
      · rw [ite_eq_left h] at hrq
        exact rightSlope_nonneg_of_reserve_le (h0 i) (hreg i) (hm i h) (hmax i h) (hstrict i h)
          hq.1 (hq.2 h) hrq
      · rw [ite_eq_right h] at hrq
        have hqs : q ∉ Ioi (acceptProb (ν i) (r i)) := by
          simp only [hrdef, ite_eq_right h, mem_Ioi, not_lt]
          exact (le_quantilePrice_iff (h0 i) ⟨hq.1.1, hq.1.2.le⟩).mp hrq
        rw [indicator_of_notMem hqs])
    (fun i => (hgood i).mono fun q hq hpos => by
      simp only [hgdef] at hpos
      split_ifs at hpos with h
      · simp only [hrdef, ite_eq_left h]
        exact reserve_le_of_rightSlope_pos (h0 i) (hreg i) (hm i h) (hmax i h) hq.1 (hq.2 h) hpos
      · exfalso
        by_cases hqs : q ∈ Ioi (acceptProb (ν i) (r i))
        · rw [indicator_of_mem hqs] at hpos; linarith [hnp i h q hq.1]
        · rw [indicator_of_notMem hqs] at hpos; exact lt_irrefl _ hpos)
    (fun i => (hgood i).mono fun q hq => by
      simp only [hgdef]; split_ifs
      · exact rightSlope_le_quantilePrice (h0 i) (hreg i) hq.1
      · by_cases hqs : q ∈ Ioi (acceptProb (ν i) (r i))
        · rw [indicator_of_mem hqs]; exact rightSlope_le_quantilePrice (h0 i) (hreg i) hq.1
        · rw [indicator_of_notMem hqs]
          exact quantilePrice_nonneg (h0 i) hq.1.1 hq.1.2.le)
    e
    (fun i => by
      simp only [hgdef, hedef]; split_ifs with h
      · simp
      · exact integral_indicator_mul_interimAlloc_le ν (h0 i) (hreg i) (hnp i h) hr0)
    hpm hp hfeas hx hupper
  have hesum : ∑ i, e i ≤ ε := by
    have hle : ∀ i, e i ≤ ε / (n + 1) := fun i => by
      simp only [hedef]
      split_ifs with h
      · exact hεn.le
      · have hri : r i = K := by simp only [hrdef, ite_eq_right h]
        rw [hri]
        exact (hK₁ i K (hKi i).1).le
    calc ∑ i, e i ≤ ∑ _ : Fin n, ε / (n + 1) := Finset.sum_le_sum fun i _ => hle i
      _ = n * (ε / (n + 1)) := by simp
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  exact ⟨r, hr0, by linarith⟩

/-! ### Benchmark form -/

/-- **From approximate reserves to the benchmark.** For regular probability laws on `[0, ∞)` and a
real number `A`, if every `ε > 0` admits `r ≥ 0` with `A ≤ 2 · eagerReserveRevenue (Measure.pi ν)
r + ε`, then `A ≤ 2 · personalizedReserveBenchmark (Measure.pi ν)`. -/
theorem le_two_mul_personalizedReserveBenchmark_of_forall (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    {A : ℝ} (hA : ∀ ε : ℝ, 0 < ε → ∃ r : Fin n → ℝ, 0 ≤ r ∧
      A ≤ 2 * eagerReserveRevenue (Measure.pi ν) r + ε) :
    A ≤ 2 * personalizedReserveBenchmark (Measure.pi ν) := by
  have hPR := isLUB_personalizedReserveBenchmark_of_isRegular ν h0 hreg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r, hr0, hAr⟩ := hA ε hε
  have := hPR.1 ⟨⟨r, hr0⟩, rfl⟩
  linarith

/-! ### Mechanism classes

Types and reports range over `[0, ∞)`. A mechanism is a measurable allocation `p` with
`p t i ∈ [0, 1]` and `∑ i, p t i ≤ 1` at every profile, and payments `x` with each `x · i`
integrable for the product law. Its interim rules `interimAlloc` and `interimPayment` at a report
`s` integrate the rule over the rivals' types with bidder `i`'s coordinate set to `s`. Three
readings of Bayesian incentive compatibility each imply the per-bidder virtual-revenue bound:

* the **standard** reading: the interim rules are incentive compatible on every `[0, b]`, that
  is, for all types and reports in `[0, ∞)`, and individually rational at type `0`. Joint
  integrability makes the payment slice at report `s` integrable only for almost every `s`;
  elsewhere `interimPayment` is a Bochner integral with its junk value;
* the **economic** reading (`…_of_slices`): additionally the payment slice at every report
  `s ≥ 0` is integrable (`SingleItemPricing.HasIntegrableReportSlices … (fun _ => Ici 0)`), so
  the interim payment is a genuine expectation at every report. The bound does not use this
  hypothesis; these statements record that it holds under that reading;
* the **carrier** reading (`…_carrier`): for each bidder a set `S i` of types of full
  `ν i`-measure on which no type gains by reporting another type of `S i`, and on which truthful
  utility is nonnegative. This is "almost every type, every report in the carrier", not "almost
  every pair". Without more, `interimPayment` on `S i` follows the same Bochner convention as
  above; the `…_carrier_of_slices` forms add payment-slice integrability at every report in
  `S i` (`SingleItemPricing.HasIntegrableReportSlices … S`), so the constraints on the carrier
  are genuine expectations. The bound does not use that hypothesis either.

The compact-density class of `PersonalizedReserveApprox` (densities on `[a i, b i]`, allocation
constraints almost everywhere) is a different set of hypotheses; no equivalence between that
class and the ones here is claimed. -/

omit [Nonempty (Fin n)] in
/-- **Per-bidder upper bound, carrier reading.** Let bidder `i`'s law `ν i` be a regular probability
law on `[0, ∞)`, let `p` be measurable with values in `[0, 1]`, let `x · i` be integrable for
`Measure.pi ν`, and let `S` satisfy `ν i Sᶜ = 0`. If no type in `S` gains by reporting another type
of `S` and truthful interim utility is nonnegative on `S`, then bidder `i`'s expected payment is
at most `limitAtZero (revenueCurve (ν i))` plus
`∫_{(0, 1]} rightSlope (revenueCurve (ν i)) q · interimAlloc … i (quantilePrice (ν i) q) dq`. -/
theorem integral_payment_le_virtualRevenue_carrier (ν : Fin n → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] {i : Fin n} (h0 : ν i (Iio 0) = 0) (hreg : IsRegular (ν i))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
    (hx : Integrable (fun t => x t i) (Measure.pi ν)) {S : Set ℝ} (hS : ν i Sᶜ = 0)
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, x t i ∂(Measure.pi ν) ≤ limitAtZero (revenueCurve (ν i)) +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve (ν i)) q *
        interimAlloc (Measure.pi ν) p i (quantilePrice (ν i) q) := by
  have hQ : ∀ t, interimAlloc (Measure.pi ν) p i t ∈ Icc (0 : ℝ) 1 := by
    intro t
    have hint : Integrable (fun b => p (Function.update b i t) i) (Measure.pi ν) :=
      Integrable.of_bound ((hpm i).comp measurable_update_left).aestronglyMeasurable 1
        (ae_of_all _ fun b => by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hp (Function.update b i t) i).1,
            (hp (Function.update b i t) i).2])
    refine ⟨integral_nonneg fun b => (hp _ i).1, ?_⟩
    calc interimAlloc (Measure.pi ν) p i t ≤ ∫ _ : Fin n → ℝ, (1 : ℝ) ∂(Measure.pi ν) :=
          integral_mono hint (integrable_const _) fun b => (hp _ i).2
      _ = 1 := by simp
  have hF : Integrable (fun q : (Fin n → ℝ) × ℝ => x (Function.update q.1 i q.2) i)
      ((Measure.pi ν).prod (ν i)) :=
    (SingleParameter.measurePreserving_update_pi ν i).integrable_comp_of_integrable hx
  have hP : Integrable (interimPayment (Measure.pi ν) x i) (ν i) := hF.integral_prod_right
  have hub := integral_payment_le_virtualRevenue_support_of_le h0 hreg hS hIC
    (fun t _ => hQ t) hIR hP zero_le_one (fun t _ => (hQ t).2)
  rw [mul_one] at hub
  rw [integral_eq_integral_interim ν i hx]
  exact hub

section Standard

variable (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
  (hreg : ∀ i, IsRegular (ν i)) {p x : (Fin n → ℝ) → Fin n → ℝ}
  (hpm : ∀ i, Measurable fun t => p t i) (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1)
  (hfeas : ∀ t, ∑ i, p t i ≤ 1) (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))

include h0 hreg hpm hp hfeas hx

/-- **Factor two at monopoly quantiles, standard reading.** Let the laws `ν i` be regular
probability laws on `[0, ∞)` and let `m i ∈ (0, 1]` be the largest maximizing quantile of bidder
`i`'s revenue curve. For a mechanism `(p, x)` with measurable allocations in `[0, 1]`, total
allocation at most `1` and integrable payments, whose interim rules are incentive compatible for
all types and reports in `[0, ∞)` and individually rational at type `0`, the expected revenue is
at most `2 · eagerReserveRevenue (Measure.pi ν) r` with `r i = quantilePrice (ν i) (m i)`, the
price at the largest maximizing quantile.

Source version: Hartline and Roughgarden (EC 2009, §3.2, Theorem 3.7) prove that, in matroid
environments with independent regular valuations having continuous densities positive on an
interval support, VCG with monopoly reserves `φᵢ⁻¹(0)` is a 2-approximation to the optimal
expected revenue. This statement is a single-item version for raw-regular laws (concave raw
revenue curve on `(0, 1]`), which allows atoms and unbounded supports; it is not their theorem. -/
theorem integral_sum_payment_le_two_mul_eagerReserve {m : Fin n → ℝ}
    (hm : ∀ i, m i ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (ν i) q ≤ revenueCurve (ν i) (m i))
    (hstrict : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, m i < q → revenueCurve (ν i) q < revenueCurve (ν i) (m i))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      2 * eagerReserveRevenue (Measure.pi ν) (fun i => quantilePrice (ν i) (m i)) :=
  integral_sum_payment_le_two_mul_eagerReserve_of_virtualBound ν h0 hreg hm hmax hstrict hpm hp
    hfeas hx fun i => integral_payment_le_virtualRevenue_interim ν (h0 i) (hreg i) hpm hp (hx i)
      (hIC i) (hIR i)

/-- **Approximate reserves, standard reading.** For regular probability laws on `[0, ∞)` and a
mechanism `(p, x)` of the class (measurable allocations in `[0, 1]`, total at most `1`,
integrable payments, interim incentive compatibility for all types and reports in `[0, ∞)`,
individual rationality at type `0`): for every `ε > 0` there is `r ≥ 0` with
`∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ε`. -/
theorem exists_reserve_two_mul_add
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin n → ℝ, 0 ≤ r ∧
      ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * eagerReserveRevenue (Measure.pi ν) r + ε :=
  exists_reserve_two_mul_add_of_virtualBound ν h0 hreg hpm hp hfeas hx
    (fun i => integral_payment_le_virtualRevenue_interim ν (h0 i) (hreg i) hpm hp (hx i)
      (hIC i) (hIR i)) hε

/-- **Benchmark form, standard reading.** For regular probability laws on `[0, ∞)`, every mechanism
`(p, x)` of the standard reading (measurable allocations in `[0, 1]`, total at most `1`,
integrable payments, interim incentive compatibility for all types and reports in `[0, ∞)`,
individual rationality at type `0`) has `∫ ∑ᵢ xᵢ ≤ 2 · personalizedReserveBenchmark
(Measure.pi ν)`. The benchmark need not be attained by a reserve vector (see the nonattainment test
for one concrete law). -/
theorem integral_sum_payment_le_two_mul_personalizedReserveBenchmark
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * personalizedReserveBenchmark (Measure.pi ν) :=
  le_two_mul_personalizedReserveBenchmark_of_forall ν h0 hreg fun _ hε =>
    exists_reserve_two_mul_add ν h0 hreg hpm hp hfeas hx hIC hIR hε

/-- **Factor two at monopoly quantiles, slice reading.** As
`integral_sum_payment_le_two_mul_eagerReserve`, for a mechanism whose payment slice is integrable
at every report `s ≥ 0` (`HasIntegrableReportSlices … (fun _ => Ici 0)`), with interim incentive
compatibility for all types and reports in `[0, ∞)` and individual rationality at type `0`: the
expected revenue is at most `2 · eagerReserveRevenue (Measure.pi ν) r` with `r i` the price at
the largest maximizing quantile of bidder `i`. The slice hypothesis is not used by the proof. -/
theorem integral_sum_payment_le_two_mul_eagerReserve_of_slices {m : Fin n → ℝ}
    (hm : ∀ i, m i ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (ν i) q ≤ revenueCurve (ν i) (m i))
    (hstrict : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, m i < q → revenueCurve (ν i) q < revenueCurve (ν i) (m i))
    (_hslices : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      2 * eagerReserveRevenue (Measure.pi ν) (fun i => quantilePrice (ν i) (m i)) :=
  integral_sum_payment_le_two_mul_eagerReserve ν h0 hreg hpm hp hfeas hx hm hmax hstrict hIC hIR

/-- **Benchmark form, slice reading.** Let the laws `ν i` be independent regular probability laws on
`[0, ∞)`, and let the mechanism `(p, x)` have measurable allocations in `[0, 1]` with total at most
`1` at each profile and integrable payments. For a mechanism of the slice reading (payment slices
integrable at every report `s ≥ 0`, interim incentive compatibility for all types and reports in
`[0, ∞)`, individual rationality at type `0`),
`∫ ∑ᵢ xᵢ ≤ 2 · personalizedReserveBenchmark (Measure.pi ν)`. -/
theorem integral_sum_payment_le_two_mul_personalizedReserveBenchmark_of_slices
    (_hslices : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * personalizedReserveBenchmark (Measure.pi ν) :=
  integral_sum_payment_le_two_mul_personalizedReserveBenchmark ν h0 hreg hpm hp hfeas hx
    hIC hIR

/-- **Factor two at monopoly quantiles, carrier reading.** Let the laws `ν i` be independent regular
probability laws on `[0, ∞)`, and let the mechanism `(p, x)` have measurable allocations in `[0, 1]`
with total at most `1` at each profile and integrable payments. For carriers `S i` with
`ν i (S i)ᶜ = 0`, if its interim rules are incentive compatible for types and reports in `S i` and
individually rational on `S i`, it earns at most `2 · eagerReserveRevenue (Measure.pi ν) r` with
`r i` the price at the largest maximizing quantile of bidder `i`. -/
theorem integral_sum_payment_le_two_mul_eagerReserve_carrier {m : Fin n → ℝ}
    (hm : ∀ i, m i ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (ν i) q ≤ revenueCurve (ν i) (m i))
    (hstrict : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, m i < q → revenueCurve (ν i) q < revenueCurve (ν i) (m i))
    {S : Fin n → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      2 * eagerReserveRevenue (Measure.pi ν) (fun i => quantilePrice (ν i) (m i)) :=
  integral_sum_payment_le_two_mul_eagerReserve_of_virtualBound ν h0 hreg hm hmax hstrict hpm hp
    hfeas hx fun i => integral_payment_le_virtualRevenue_carrier ν (h0 i) (hreg i) hpm hp (hx i)
      (hS i) (hIC i) (hIR i)

/-- **Benchmark form, carrier reading.** Let the laws `ν i` be independent regular probability laws
on `[0, ∞)`, and let the mechanism `(p, x)` have measurable allocations in `[0, 1]` with total at
most `1` at each profile and integrable payments. For carriers `S i` with `ν i (S i)ᶜ = 0`, a
mechanism whose interim rules are incentive compatible for types and reports in `S i` and
individually rational on `S i` has `∫ ∑ᵢ xᵢ ≤ 2 · personalizedReserveBenchmark (Measure.pi ν)`. -/
theorem integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier
    {S : Fin n → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * personalizedReserveBenchmark (Measure.pi ν) :=
  le_two_mul_personalizedReserveBenchmark_of_forall ν h0 hreg fun _ hε =>
    exists_reserve_two_mul_add_of_virtualBound ν h0 hreg hpm hp hfeas hx
      (fun i => integral_payment_le_virtualRevenue_carrier ν (h0 i) (hreg i) hpm hp (hx i)
        (hS i) (hIC i) (hIR i)) hε

/-- **Approximate reserves, carrier reading.** Let the laws `ν i` be independent regular probability
laws on `[0, ∞)`, and let the mechanism `(p, x)` have measurable allocations in `[0, 1]` with total
at most `1` at each profile and integrable payments. For carriers `S i` with `ν i (S i)ᶜ = 0` and a
mechanism whose interim rules are incentive compatible for types and reports in `S i` and
individually rational on `S i`: for every `ε > 0` there is `r ≥ 0` with
`∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ε`. -/
theorem exists_reserve_two_mul_add_carrier
    {S : Fin n → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin n → ℝ, 0 ≤ r ∧
      ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * eagerReserveRevenue (Measure.pi ν) r + ε :=
  exists_reserve_two_mul_add_of_virtualBound ν h0 hreg hpm hp hfeas hx
    (fun i => integral_payment_le_virtualRevenue_carrier ν (h0 i) (hreg i) hpm hp (hx i)
      (hS i) (hIC i) (hIR i)) hε

/-- **Approximate reserves, slice reading.** Let the laws `ν i` be independent regular probability
laws on `[0, ∞)`, and let the mechanism `(p, x)` have measurable allocations in `[0, 1]` with total
at most `1` at each profile and integrable payments. For a mechanism whose payment slices are
integrable at every report `s ≥ 0`, with interim incentive compatibility for all types and reports
in `[0, ∞)` and individual rationality at type `0`: for every `ε > 0` there is `r ≥ 0` with
`∫ ∑ᵢ xᵢ ≤ 2 · eagerReserveRevenue (Measure.pi ν) r + ε`. The slice hypothesis is not used by the
proof. -/
theorem exists_reserve_two_mul_add_of_slices
    (_hslice : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Fin n → ℝ, 0 ≤ r ∧
      ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * eagerReserveRevenue (Measure.pi ν) r + ε :=
  exists_reserve_two_mul_add ν h0 hreg hpm hp hfeas hx hIC hIR hε

/-- **Factor two at monopoly quantiles, carrier reading with slices.** Let the laws `ν i` be
independent regular probability laws on `[0, ∞)`, and let the mechanism `(p, x)` have measurable
allocations in `[0, 1]` with total at most `1` at each profile and integrable payments. For carriers
`S i` with `ν i (S i)ᶜ = 0`, payment slices integrable at every report in `S i`
(`HasIntegrableReportSlices … S`), and interim rules incentive compatible for types and reports in
`S i` and individually rational on `S i`, the expected revenue is at most
`2 · eagerReserveRevenue (Measure.pi ν) r` with `r i` the price at the largest maximizing quantile
of bidder `i`. The slice hypothesis is not used by the proof. -/
theorem integral_sum_payment_le_two_mul_eagerReserve_carrier_of_slices {m : Fin n → ℝ}
    (hm : ∀ i, m i ∈ Ioc (0 : ℝ) 1)
    (hmax : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, revenueCurve (ν i) q ≤ revenueCurve (ν i) (m i))
    (hstrict : ∀ i, ∀ q ∈ Ioc (0 : ℝ) 1, m i < q → revenueCurve (ν i) q < revenueCurve (ν i) (m i))
    {S : Fin n → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    (_hslice : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x S)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      2 * eagerReserveRevenue (Measure.pi ν) (fun i => quantilePrice (ν i) (m i)) :=
  integral_sum_payment_le_two_mul_eagerReserve_carrier ν h0 hreg hpm hp hfeas hx hm hmax hstrict
    hS hIC hIR

/-- **Benchmark form, carrier reading with slices.** Let the laws `ν i` be independent regular
probability laws on `[0, ∞)`, and let the mechanism `(p, x)` have measurable allocations in `[0, 1]`
with total at most `1` at each profile and integrable payments. For carriers `S i` with
`ν i (S i)ᶜ = 0`, payment slices integrable at every report in `S i`, and interim rules incentive
compatible for types and reports in `S i` and individually rational on `S i`,
`∫ ∑ᵢ xᵢ ≤ 2 · personalizedReserveBenchmark (Measure.pi ν)`. -/
theorem integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier_of_slices
    {S : Fin n → Set ℝ} (hS : ∀ i, ν i (S i)ᶜ = 0)
    (_hslice : SingleItemPricing.HasIntegrableReportSlices (Measure.pi ν) x S)
    (hIC : ∀ i, ∀ s ∈ S i, ∀ t ∈ S i, t * interimAlloc (Measure.pi ν) p i s -
      interimPayment (Measure.pi ν) x i s ≤
        truthfulUtility (interimAlloc (Measure.pi ν) p i) (interimPayment (Measure.pi ν) x i) t)
    (hIR : ∀ i, ∀ t ∈ S i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) t) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * personalizedReserveBenchmark (Measure.pi ν) :=
  integral_sum_payment_le_two_mul_personalizedReserveBenchmark_carrier ν h0 hreg hpm hp hfeas hx
    hS hIC hIR

end Standard

/-! ### Packaged: attained monopoly revenue, bounded supports -/

/-- **Monopoly reserves when every monopoly revenue is attained.** For regular probability laws on
`[0, ∞)` whose revenue curves attain their suprema on `(0, 1]`, there are reserves `r i ≥ 0`, each a
monopoly price of bidder `i` (no posted price earns more from bidder `i` alone; the proof takes the
price at the largest maximizing quantile), such that every feasible mechanism (measurable allocation
probabilities in `[0, 1]` summing to at most `1`, integrable payments) that is interim incentive
compatible and individually rational at value `0` (the standard reading) earns, under the
independent laws `Measure.pi ν`, at most `2 · eagerReserveRevenue (Measure.pi ν) r`. The same `r`
serves every such mechanism. This packaged form supplies only the standard reading; for the other
readings, apply `integral_sum_payment_le_two_mul_eagerReserve_of_slices`, `…_carrier` or
`…_carrier_of_slices` to the largest maximizing quantiles from `exists_largest_maximizer`. -/
theorem exists_monopolyReserve_two_mul (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    (hatt : ∀ i, ∃ m₀ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Ioc (0 : ℝ) 1,
      revenueCurve (ν i) q ≤ revenueCurve (ν i) m₀) :
    ∃ r : Fin n → ℝ, 0 ≤ r ∧
      (∀ i p, p * acceptProb (ν i) p ≤ r i * acceptProb (ν i) (r i)) ∧
      ∀ {p x : (Fin n → ℝ) → Fin n → ℝ}, (∀ i, Measurable fun t => p t i) →
        (∀ t i, p t i ∈ Icc (0 : ℝ) 1) → (∀ t, ∑ i, p t i ≤ 1) →
        (∀ i, Integrable (fun t => x t i) (Measure.pi ν)) →
        (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
          (interimPayment (Measure.pi ν) x i) 0 b) →
        (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
          (interimPayment (Measure.pi ν) x i) 0) →
        ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * eagerReserveRevenue (Measure.pi ν) r := by
  have hex : ∀ i, ∃ m ∈ Ioc (0 : ℝ) 1, (∀ q ∈ Ioc (0 : ℝ) 1,
      revenueCurve (ν i) q ≤ revenueCurve (ν i) m) ∧
      ∀ q ∈ Ioc (0 : ℝ) 1, m < q → revenueCurve (ν i) q < revenueCurve (ν i) m := fun i => by
    obtain ⟨m₀, hm₀, hmax₀⟩ := hatt i
    exact exists_largest_maximizer (h0 i) (hreg i) hm₀ hmax₀
  choose m hm hmax hstrict using hex
  refine ⟨fun i => quantilePrice (ν i) (m i),
    fun i => quantilePrice_nonneg (h0 i) (hm i).1 (hm i).2,
    fun i p => mul_acceptProb_le_quantilePrice_max (h0 i) (hm i) (hmax i) p, ?_⟩
  intro p x hpm hp hfeas hx hIC hIR
  exact integral_sum_payment_le_two_mul_eagerReserve ν h0 hreg hpm hp hfeas hx hm hmax hstrict
    hIC hIR

/-- **Bounded supports.** For independent regular laws on `[0, ∞)` with bounded supports (atoms
allowed, in particular top atoms), there are reserves `r i ≥ 0`, each a monopoly price of bidder
`i`, such that every mechanism of the standard reading earns at most
`2 · eagerReserveRevenue (Measure.pi ν) r` (the only reading this packaged form supplies; see
`exists_monopolyReserve_two_mul`). -/
theorem exists_monopolyReserve_two_mul_of_bounded (ν : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0) (hreg : ∀ i, IsRegular (ν i))
    (hB : ∀ i, ∃ B, ∀ p, B < p → acceptProb (ν i) p = 0) :
    ∃ r : Fin n → ℝ, 0 ≤ r ∧
      (∀ i p, p * acceptProb (ν i) p ≤ r i * acceptProb (ν i) (r i)) ∧
      ∀ {p x : (Fin n → ℝ) → Fin n → ℝ}, (∀ i, Measurable fun t => p t i) →
        (∀ t i, p t i ∈ Icc (0 : ℝ) 1) → (∀ t, ∑ i, p t i ≤ 1) →
        (∀ i, Integrable (fun t => x t i) (Measure.pi ν)) →
        (∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
          (interimPayment (Measure.pi ν) x i) 0 b) →
        (∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
          (interimPayment (Measure.pi ν) x i) 0) →
        ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 2 * eagerReserveRevenue (Measure.pi ν) r :=
  exists_monopolyReserve_two_mul ν h0 hreg fun i => by
    obtain ⟨B, hB⟩ := hB i
    exact exists_maximizer_of_bounded (h0 i) (hreg i) hB

end MathlibExt.GameTheory.MechanismDesign.PersonalizedReserve
