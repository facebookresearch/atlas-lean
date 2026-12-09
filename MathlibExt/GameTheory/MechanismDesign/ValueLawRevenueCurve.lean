/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing

public section

/-! # The raw revenue curve of the value law of a concave curve

For `r : ℝ → ℝ` continuous and concave on `[0, 1]` with `r(0) ≥ 0`, `valueLaw r` is the law of
the price `r(U)/U` at a uniform quantile `U ∈ (0, 1]` (`RevenueCurveLaw`). The raw quantile
vocabulary of `SingleItemPricing` reads any law `μ` back as a curve: `quantilePrice μ q` is the
real supremum of prices accepted with probability at least `q`, and
`revenueCurve μ q = q · quantilePrice μ q`. For the law of `r` this gives back `r`:

* `quantilePrice_valueLaw`: for `q ∈ (0, 1]`, the price of quantile `q` is `r(q)/q`;
* `revenueCurve_valueLaw_eqOn`: the raw revenue curve equals `r` on `(0, 1]`; this says nothing at
  `q = 0`, where the raw curve of every law is `0` by definition, whatever `r(0)` is;
* `isRegular_valueLaw`: the law is regular in the raw sense (`IsRegular`: the raw revenue curve is
  concave on `(0, 1]`);
* `limitAtZero_revenueCurve_valueLaw`: if also `r(1) ≥ 0`, the right limit of the raw revenue
  curve at `0` is `r(0)`;
* `valueLaw_Iio_zero`: if also `r(1) ≥ 0`, the law puts no mass on negative values.

The support conclusion can fail without `r(1) ≥ 0`: for `r(q) = 1/2 - q` the law puts probability
`1/2` on negative values. This is not a counterexample to a right-limit identity.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1. The paper (§2.3) defines the revenue-quantile curve of a
distribution `F_i` by `r_i(q) = q · max {p ∈ (0, ∞] : F_i(p) ≤ 1 - q}` for `q ∈ (0, 1]` and
`r_i(0) = lim_{p → ∞} p (1 - F_i(p))`, calls `F_i` regular when this curve is continuous and
concave on `[0, 1]`, and passes between curve and distribution freely (Appendix A, Fact 5). It does
not state the results below: they check that two encodings of this library agree, the law built
from a curve (`valueLaw`) and the raw curve read off a law (`revenueCurve`). The paper's endpoint
value `r_i(0)` corresponds here to the right limit `limitAtZero`, not to the raw value at `0`.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
  (h0 : 0 ≤ r 0)
include hr hc h0

/-- **The price of a quantile.** If `r` is continuous and concave on `[0, 1]` with `r(0) ≥ 0`,
then for every `q` with `0 < q ≤ 1`, `quantilePrice (valueLaw r) q = r(q)/q`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 and Appendix A, Fact 5, give the
paper’s quantile convention. The equality here identifies this library’s price for the law of
`r(U)/U`. The paper does not state this identity between library constructions. -/
theorem quantilePrice_valueLaw {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    quantilePrice (valueLaw r) q = r q / q := by
  have hs : {v | q ≤ acceptProb (valueLaw r) v} = Iic (r q / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb, valueLaw_real_Ici hr hc h0, le_div_iff₀ hq.1]
    constructor
    · intro h
      exact (mem_sellSet_of_le hr h0 (sellQuantile_mem hc h0 v) hq.1 h).2
    · intro h
      exact le_csSup (bddAbove_sellSet v) ⟨⟨hq.1.le, hq.2⟩, h⟩
  rw [quantilePrice, hs, csSup_Iic]

/-- **The raw revenue curve is `r` on `(0, 1]`.** If `r` is continuous and concave on `[0, 1]`
with `r(0) ≥ 0`, then `revenueCurve (valueLaw r) q = r(q)` for every `q` with `0 < q ≤ 1`. Nothing
is claimed at `q = 0`: there `revenueCurve (valueLaw r) 0 = 0` by definition, which differs from
`r(0)` when `r(0) > 0`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 defines the curve at positive
quantiles separately from its endpoint. The equality here is derived from the library’s
quantile-price formula for `valueLaw`. -/
theorem revenueCurve_valueLaw_eqOn :
    EqOn (revenueCurve (valueLaw r)) r (Ioc (0 : ℝ) 1) := fun q hq => by
  rw [revenueCurve, quantilePrice_valueLaw hr hc h0 hq, mul_div_cancel₀ _ hq.1.ne']

/-- **The value law is regular.** If `r` is continuous and concave on `[0, 1]` with `r(0) ≥ 0`,
then `IsRegular (valueLaw r)`: the raw revenue curve is concave on `(0, 1]`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 describes regularity through
revenue-curve concavity. The library’s `IsRegular` follows from agreement on `(0, 1]`. -/
theorem isRegular_valueLaw : IsRegular (valueLaw r) :=
  (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr fun _ hq =>
    (revenueCurve_valueLaw_eqOn hr hc h0 hq).symm

omit hc in
/-- A concave curve on `[0, 1]` with `r(0) ≥ 0` and `r(1) ≥ 0` is nonnegative on `[0, 1]`. -/
private lemma nonneg_of_endpoints (h1 : 0 ≤ r 1) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ r q := by
  have h := hr.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (sub_nonneg.mpr hq.2) hq.1 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) h0, mul_nonneg hq.1 h1]

/-- **The right limit at `0` is `r(0)`.** If `r` is continuous and concave on `[0, 1]` with
`r(0) ≥ 0` and `r(1) ≥ 0`, then `limitAtZero (revenueCurve (valueLaw r)) = r(0)`: the raw revenue
curve tends to `r(0)` as `q → 0⁺`, although its value at `0` is `0`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §2.3 specifies a separate endpoint
revenue. This equality follows from agreement at positive quantiles and continuity of `r`. -/
theorem limitAtZero_revenueCurve_valueLaw (h1 : 0 ≤ r 1) :
    limitAtZero (revenueCurve (valueLaw r)) = r 0 := by
  have heq := revenueCurve_valueLaw_eqOn hr hc h0
  have hlim := tendsto_limitAtZero (isRegular_valueLaw hr hc h0) fun q hq => by
    rw [heq hq]; exact nonneg_of_endpoints hr h0 h1 ⟨hq.1.le, hq.2⟩
  have hm : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have hr0 : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) :=
    ((hc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hm).tendsto
  refine tendsto_nhds_unique hlim (hr0.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact (heq ⟨hq.1, hq.2.le⟩).symm

/-- **No negative values.** If `r` is continuous and concave on `[0, 1]` with `r(0) ≥ 0` and
`r(1) ≥ 0`, then `valueLaw r (Iio 0) = 0`.

Source: for the distribution/quantile-curve convention, see Jin, Lu, Qi, Tang and Xiao,
arXiv:1811.00763v1, §2.3 and Appendix A, Fact 5. This support statement is derived for the
library’s `valueLaw`; it is not a separate theorem asserted in the source. -/
theorem valueLaw_Iio_zero (h1 : 0 ≤ r 1) : valueLaw r (Iio 0) = 0 := by
  have hs : sellQuantile r 0 = 1 :=
    le_antisymm (sellQuantile_mem hc h0 0).1.2
      (le_csSup (bddAbove_sellSet 0) ⟨⟨zero_le_one, le_rfl⟩, by rw [zero_mul]; exact h1⟩)
  have h := valueLaw_real_Iio hr hc h0 0
  rw [hs, sub_self, measureReal_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (measure_ne_top _ _)] at h
  exact h

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
