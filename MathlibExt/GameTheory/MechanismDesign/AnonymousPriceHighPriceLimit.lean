/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RegularHighPriceLimit
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPrice

@[expose] public section

/-! # Anonymous-pricing revenue at high prices (Lemma 10 of Jin, Lu, Qi, Tang and Xiao)

For finitely many independent buyers with laws `μ i` on `[0, ∞)` whose raw revenue curves are
concave on `(0, 1]`, the expected receipt of the common posted price `p`,
the integral of `anonymousReceipt p` against `Measure.pi μ`, tends to
`∑ᵢ limitAtZero (revenueCurve (μ i))` as `p → ∞` (`tendsto_integral_anonymousReceipt_atTop`).
This is a limit: no finite price need earn the sum. For one equal-revenue buyer of curve `1 - q`
the receipt is `p / (p + 1) < 1` at every price `p ≥ 0`, while the limit is `1`. The algebraic
step is `tendsto_mul_one_sub_prod`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 10.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **High-price limit of one minus a product.** For a finite family of real functions `fᵢ`, if
`p (1 - fᵢ(p)) → cᵢ` for each `i`, then
`p (1 - ∏ᵢ fᵢ(p)) → ∑ᵢ cᵢ` as `p → ∞`. -/
theorem tendsto_mul_one_sub_prod : ∀ {n : ℕ} (f : Fin n → ℝ → ℝ) (c : Fin n → ℝ),
    (∀ i, Tendsto (fun p => p * (1 - f i p)) atTop (𝓝 (c i))) →
    Tendsto (fun p => p * (1 - ∏ i, f i p)) atTop (𝓝 (∑ i, c i))
  | 0, f, c, _ => by simp
  | n + 1, f, c, h => by
    have ih := tendsto_mul_one_sub_prod (fun i => f i.succ) (fun i => c i.succ) (fun i => h i.succ)
    have h0 := h 0
    -- `1 - P → 0`
    have hP0 : Tendsto (fun p => 1 - ∏ i : Fin n, f i.succ p) atTop (𝓝 0) := by
      have := ih.div_atTop tendsto_id
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with p hp
      simp only [id]; field_simp
    have key : Tendsto (fun p => p * (1 - f 0 p) + p * (1 - ∏ i : Fin n, f i.succ p) -
        p * (1 - f 0 p) * (1 - ∏ i : Fin n, f i.succ p)) atTop
        (𝓝 (c 0 + ∑ i : Fin n, c i.succ - c 0 * 0)) :=
      (h0.add ih).sub (h0.mul hP0)
    rw [Fin.sum_univ_succ, show c 0 + ∑ i : Fin n, c i.succ - c 0 * 0 =
      c 0 + ∑ i : Fin n, c i.succ by ring] at *
    refine key.congr fun p => ?_
    rw [Fin.prod_univ_succ]; ring

/-- **Lemma 10 for value laws.** For finitely many independent buyers with probability laws `μ i`
on `[0, ∞)` whose raw revenue curves are concave on `(0, 1]`, the expected receipt of the common
posted price `p` tends to `∑ᵢ limitAtZero (revenueCurve (μ i))` as `p → ∞`. This is the sum
of the right
limits of the raw curves at zero, not the sum
of their values at zero or a claim that a finite price attains it.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 10 (Appendix C.2). The source writes
`∑ᵢ rᵢ(0)` with `rᵢ(0) = lim_{p→∞} p (1 - Fᵢ(p))`. -/
theorem tendsto_integral_anonymousReceipt_atTop {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (h0 : ∀ i, μ i (Iio 0) = 0) (hr : ∀ i, IsRegular (μ i)) :
    Tendsto (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi μ) atTop
      (𝓝 (∑ i, limitAtZero (revenueCurve (μ i)))) := by
  simp only [expectedAnonymousRevenue_eq]
  refine tendsto_mul_one_sub_prod (fun i p => (μ i).real (Iio p)) _ fun i => ?_
  refine (tendsto_mul_real_Ici_limitAtZero (h0 i) (hr i)).congr fun p => ?_
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
