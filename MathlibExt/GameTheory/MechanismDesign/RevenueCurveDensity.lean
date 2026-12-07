/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing
public import MathlibExt.GameTheory.MechanismDesign.MonotoneHazardRegularity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-! # The slope of the revenue curve is the virtual value

For a probability law `μ` on `ℝ`, write `S(p) = acceptProb μ p = μ [p, ∞)` for the probability
that a value accepts the price `p`, `v(q) = quantilePrice μ q` for the price at sale quantile
`q`, and `P(q) = revenueCurve μ q = q v(q)` for the raw revenue curve.

* `hasDerivAt_revenueCurve_of_hasDerivAt_acceptProb`: if, on an open interval `I` of prices,
  `S` has derivative `-g(p)` with `g(p) > 0`, then at every price `p ∈ I` the quantile price of
  `S(p)` is `p`, the quantile price has derivative `-1/g(p)` at `S(p)`, and the revenue curve has
  derivative `p - S(p)/g(p)` at `S(p)`. This is the step `v'(q) = -1/g(v(q))` of the source.
* `concaveOn_revenueCurve_iff_of_hasDerivAt_acceptProb`: if moreover every quantile in `(0, 1)`
  is `S(p)` for some `p ∈ I`, the revenue curve is concave on `(0, 1)` if and only if
  `p ↦ p - S(p)/g(p)` is nondecreasing on `I`.
* The compact case `[a, b]`. If `μ` has the continuous density `g` on `[a, b]`, positive on
  `(a, b)`, in the sense that `S(p) = 1 - ∫_a^p g` on `[a, b]` with `∫_a^b g = 1`, then:
  `hasDerivAt_revenueCurve_of_density_Icc`: for every `q ∈ (0, 1)` the quantile price lies in
  `(a, b)` and `P'(q) = φ(v(q))` for Myerson's virtual value
  `φ = SingleParameter.virtualValue g a b`;
  `revenueCurve_one_of_density_Icc`: `v(1) = a`, `P(1) = a` and `P(q) → a` as `q ↑ 1`;
  `isRegular_iff_of_density_Icc`: `IsRegular μ` (concavity of `P` on `(0, 1]`) holds if and only
  if `φ` is nondecreasing on `(a, b)`; and with a monotone hazard the law is regular
  (`isRegular_of_monotoneOn_hazard_Icc`).
* The half-line case `[a, ∞)`, with `S(p) = 1 - ∫_a^p g` for `p ≥ a`:
  `hasDerivAt_revenueCurve_of_density_Ici`, `revenueCurve_one_of_density_Ici`,
  `isRegular_iff_of_density_Ici` and `isRegular_of_monotoneOn_hazard_Ici`. No moment of `μ` is
  assumed. (Remark, not stated by a declaration: `∫_a^∞ g = 1` follows from `μ` being a
  probability law.)

In both cases the lower support end `a` may be negative.

The derivative is claimed only at interior quantiles `q ∈ (0, 1)`. At `q = 0`, `v(0) = 0` by the
convention for `sSup` in `ℝ`, and an unbounded law such as the equal-revenue law has `P(q) = 1` on
`(0, 1]` but `P(0) = 0`, so `P` is not differentiable at `0`; regularity is concavity on `(0, 1]`
and does not involve `q = 0`. At `q = 1` the curve is left-continuous, which is what concavity on
`(0, 1]` needs, but it has no two-sided derivative in general: beyond `1` it is `0` by the same
convention. At an atom the identity fails: for a triangular law, `P` has a kink at the quantile
of its top atom (see the tests).

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1). Their §2.2 calls a law regular when its virtual value is nondecreasing, and
§2.3 records, as standard facts about regular laws, that regularity is equivalent to a continuous
concave revenue-quantile curve and that the virtual value at the price `r(q)/q` is the right
derivative of the curve. Their curve `r(q) = q · max {p : F(p) ≤ 1 - q}`, with the
left-continuous `F(p) = P[v < p]`, is `revenueCurve`. Here the two-sided derivative is proved
from a density, without assuming regularity. The virtual value
`φ(v) = v - (1 - G(v)) / g(v)` is Myerson, “Optimal auction design”, 1981, (5.1).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {I : Set ℝ} {g : ℝ → ℝ}

/-- A concave function on `(0, 1)` that is differentiable there and left-continuous at `1` is
concave on `(0, 1]`: it is concave on each `[q₀, 1]` with `0 < q₀ < 1`. Behaviour at `0` plays no
role. -/
private lemma concaveOn_Ioc_of_Ioo {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) f)
    (hd : ∀ q ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ f q) (h1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1))) :
    ConcaveOn ℝ (Ioc (0 : ℝ) 1) f := by
  have hq₀ : ∀ q₀ ∈ Ioo (0 : ℝ) 1, ConcaveOn ℝ (Icc q₀ 1) f := by
    intro q₀ hq₀
    have hcont : ContinuousOn f (Icc q₀ 1) := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with h | hlt
      · subst h
        have : ContinuousWithinAt f (Iic 1) 1 := by
          rw [← insert_Iio, continuousWithinAt_insert_self]; exact h1
        exact this.mono fun y (hy : y ∈ Icc q₀ 1) => hy.2
      · exact (hd x ⟨hq₀.1.trans_le hx.1, hlt⟩).continuousAt.continuousWithinAt
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc q₀ 1) hcont ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hd x ⟨hq₀.1.trans hx.1, hx.2⟩).differentiableWithinAt
    · rw [interior_Icc]
      exact (hc.antitoneOn_deriv hd).mono fun x hx => ⟨hq₀.1.trans hx.1, hx.2⟩
  refine ⟨convex_Ioc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  have h0 : min (min x y) (1 / 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (lt_min hx.1 hy.1) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  exact (hq₀ _ h0).2 ⟨(min_le_left _ _).trans (min_le_left _ _), hx.2⟩
    ⟨(min_le_left _ _).trans (min_le_right _ _), hy.2⟩ hs ht hst

section Survival

omit [IsProbabilityMeasure μ] in
private lemma strictAntiOn_acceptProb (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p) :
    StrictAntiOn (acceptProb μ) I :=
  strictAntiOn_of_deriv_neg hIc.convex (fun p hp => (hd p hp).continuousAt.continuousWithinAt)
    fun p hp => by
      rw [hI.interior_eq] at hp
      rw [(hd p hp).deriv]
      linarith [hg p hp]

/-- Above a price of `I` the acceptance probability is strictly smaller. -/
private lemma acceptProb_lt_of_lt (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p) {p x : ℝ}
    (hp : p ∈ I) (hpx : p < x) :
    acceptProb μ x < acceptProb μ p := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI p hp
  set w := min (p + ε / 2) ((p + x) / 2)
  have hpw : p < w := lt_min (by linarith) (by linarith)
  have hwx : w ≤ x := (min_le_right _ _).trans (by linarith)
  have hw : w ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (p + ε / 2) ((p + x) / 2)])
  exact (acceptProb_antitone hwx).trans_lt (strictAntiOn_acceptProb hI hIc hd hg hp hw hpw)

/-- At a price of `I`, the quantile price of its acceptance probability is that price. -/
private theorem quantilePrice_acceptProb_of_hasDerivAt (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p)
    {p : ℝ} (hp : p ∈ I) :
    quantilePrice μ (acceptProb μ p) = p := by
  have h : {x | acceptProb μ p ≤ acceptProb μ x} = Iic p := by
    ext x
    simp only [mem_ofPred_eq, mem_Iic]
    constructor
    · intro h
      by_contra hx
      exact absurd h (not_le.2 (acceptProb_lt_of_lt hI hIc hd hg hp (lt_of_not_ge hx)))
    · exact fun hx => acceptProb_antitone hx
  rw [quantilePrice, h, csSup_Iic]

/-- Around `S(p)`, every quantile is the acceptance probability of a price of `I`, and the
quantile price is that price. -/
private lemma eventually_eq_acceptProb (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p) {p : ℝ}
    (hp : p ∈ I) :
    ∀ᶠ q in 𝓝 (acceptProb μ p), ∃ x ∈ I, acceptProb μ x = q ∧ quantilePrice μ q = x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI p hp
  have h1 : p - ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have h2 : p + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hanti := strictAntiOn_acceptProb hI hIc hd hg
  have hlo := hanti hp h2 (by linarith)
  have hhi := hanti h1 hp (by linarith)
  have hcont : ContinuousOn (acceptProb μ) (Icc (p - ε / 2) (p + ε / 2)) := fun x hx =>
    (hd x (hIc.out h1 h2 hx)).continuousAt.continuousWithinAt
  filter_upwards [Ioo_mem_nhds hlo hhi] with q hq
  obtain ⟨x, hx, hxq⟩ := intermediate_value_Icc' (by linarith) hcont (Ioo_subset_Icc_self hq)
  have hxI : x ∈ I := hIc.out h1 h2 hx
  exact ⟨x, hxI, hxq, hxq ▸ quantilePrice_acceptProb_of_hasDerivAt hI hIc hd hg hxI⟩

private lemma continuousAt_quantilePrice (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p) {p : ℝ}
    (hp : p ∈ I) :
    ContinuousAt (quantilePrice μ) (acceptProb μ p) := by
  have hanti := strictAntiOn_acceptProb hI hIc hd hg
  have hq0 := quantilePrice_acceptProb_of_hasDerivAt hI hIc hd hg hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI p hp
  rw [ContinuousAt, hq0]
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- a price `c' ∈ (c, p)` in `I` sells with larger probability
    set c' := max c (p - ε / 2)
    have hc'I : c' ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by
        simp only [c', sub_nonpos]; exact max_le hc.le (by linarith))]
      have : p - ε / 2 ≤ c' := le_max_right _ _
      linarith)
    have hc'p : c' < p := max_lt hc (by linarith)
    filter_upwards [gt_mem_nhds (hanti hc'I hp hc'p),
      eventually_eq_acceptProb hI hIc hd hg hp] with q hq ⟨x, hx, hxq, hqx⟩
    rw [hqx]
    refine lt_of_le_of_lt (le_max_left c (p - ε / 2)) ?_
    by_contra h
    push Not at h
    have := hanti.antitoneOn hx hc'I h
    rw [hxq] at this
    linarith
  · set c' := min c (p + ε / 2)
    have hc'I : c' ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by
        simp only [c', sub_nonneg]; exact le_min hc.le (by linarith))]
      have : c' ≤ p + ε / 2 := min_le_right _ _
      linarith)
    have hpc' : p < c' := lt_min hc (by linarith)
    filter_upwards [lt_mem_nhds (hanti hp hc'I hpc'),
      eventually_eq_acceptProb hI hIc hd hg hp] with q hq ⟨x, hx, hxq, hqx⟩
    rw [hqx]
    refine lt_of_lt_of_le ?_ (min_le_left c (p + ε / 2))
    by_contra h
    push Not at h
    have := hanti.antitoneOn hc'I hx h
    rw [hxq] at this
    linarith

/-- **The slope of the revenue curve at a price with a positive density.** For a probability
law, let `I` be an open interval on which the acceptance probability `S(p) = μ [p, ∞)` has
derivative `-g(p)` with `g(p) > 0`. Then for every `p ∈ I`, at the quantile `q = S(p)`:

* the quantile price is `p`, that is, `v(q) = p`;
* the quantile price has derivative `-1/g(p)`, the inverse-function step `v'(q) = -1/g(v(q))`;
* the revenue curve `P(q) = q v(q)` has derivative `p - S(p)/g(p)`, the virtual value at `p`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §2.3, where for regular laws the virtual value at `r(q)/q` is stated to be
the right derivative of the revenue-quantile curve; Myerson, “Optimal auction design”, 1981,
(5.1), for the virtual value. -/
theorem hasDerivAt_revenueCurve_of_hasDerivAt_acceptProb (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p)
    {p : ℝ} (hp : p ∈ I) :
    quantilePrice μ (acceptProb μ p) = p ∧
      HasDerivAt (quantilePrice μ) (-(g p)⁻¹) (acceptProb μ p) ∧
      HasDerivAt (revenueCurve μ) (p - acceptProb μ p / g p) (acceptProb μ p) := by
  have hq0 := quantilePrice_acceptProb_of_hasDerivAt hI hIc hd hg hp
  have hinv : HasDerivAt (quantilePrice μ) (-g p)⁻¹ (acceptProb μ p) := by
    refine HasDerivAt.of_local_left_inverse (continuousAt_quantilePrice hI hIc hd hg hp)
      (by rw [hq0]; exact hd p hp) (by linarith [hg p hp]) ?_
    filter_upwards [eventually_eq_acceptProb hI hIc hd hg hp] with q ⟨x, _, hxq, hqx⟩
    rw [hqx, hxq]
  rw [inv_neg] at hinv
  refine ⟨hq0, hinv, ?_⟩
  have h := (hasDerivAt_id (acceptProb μ p)).mul hinv
  simp only [id, one_mul, hq0] at h
  have he : p + acceptProb μ p * -(g p)⁻¹ = p - acceptProb μ p / g p := by ring
  rw [he] at h
  exact h

/-- Every price of `I` sells with probability strictly between `0` and `1`. -/
private theorem acceptProb_mem_Ioo_of_hasDerivAt (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p) {p : ℝ}
    (hp : p ∈ I) :
    acceptProb μ p ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI p hp
  have h1 : p - ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have h2 : p + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hanti := strictAntiOn_acceptProb hI hIc hd hg
  exact ⟨(acceptProb_nonneg _).trans_lt (hanti hp h2 (by linarith)),
    (hanti h1 hp (by linarith)).trans_le (acceptProb_le_one _)⟩

/-- **The virtual-value slope at every interior quantile.** Let `S(p) = μ [p, ∞)` for a
probability law μ. On an open interval `I`, assume `S` has derivative `-g(p)` with `g(p) > 0`
at every `p ∈ I`, and assume the image `S(I)` contains `(0, 1)`. For each `0 < q < 1`, its
quantile price `v` belongs to `I`, it sells with probability `q`, and the raw revenue curve has
derivative `v - q/g(v)` there.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §2.3, state for regular laws that the virtual value at `r(q)/q` is the
right derivative of the revenue-quantile curve. The two-sided derivative from a density, without
assuming regularity, is proved here. Myerson, “Optimal auction design”, 1981, (5.1), for the
virtual value. -/
theorem hasDerivAt_revenueCurve_of_surjOn_acceptProb (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p)
    (hsurj : ∀ q ∈ Ioo (0 : ℝ) 1, ∃ p ∈ I, acceptProb μ p = q) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    quantilePrice μ q ∈ I ∧ acceptProb μ (quantilePrice μ q) = q ∧
      HasDerivAt (revenueCurve μ)
        (quantilePrice μ q - acceptProb μ (quantilePrice μ q) / g (quantilePrice μ q)) q := by
  obtain ⟨p, hp, rfl⟩ := hsurj q hq
  obtain ⟨h0, -, h2⟩ := hasDerivAt_revenueCurve_of_hasDerivAt_acceptProb hI hIc hd hg hp
  rw [h0]
  exact ⟨hp, rfl, h2⟩

/-- **Interior concavity and virtual values.** Let `S(p) = μ [p, ∞)` for a probability law μ. On
an open interval `I`, assume `S` has derivative `-g(p)` with `g(p) > 0` at every `p ∈ I`, and
assume the image `S(I)` contains `(0, 1)`. The raw revenue curve is concave on the open quantile
interval `(0, 1)` exactly when `p ↦ p - S(p)/g(p)` is nondecreasing on `I`. This declaration
makes no claim at the endpoints.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §§2.2–2.3, define regularity by a nondecreasing virtual value and state,
as a standard fact, that it is equivalent to a continuous concave revenue-quantile curve on
`[0, 1]`. This interior form, for a positive derivative of the acceptance probability, is proved
here. -/
theorem concaveOn_revenueCurve_iff_of_hasDerivAt_acceptProb (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ p ∈ I, HasDerivAt (acceptProb μ) (-g p) p) (hg : ∀ p ∈ I, 0 < g p)
    (hsurj : ∀ q ∈ Ioo (0 : ℝ) 1, ∃ p ∈ I, acceptProb μ p = q) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (revenueCurve μ) ↔
      MonotoneOn (fun p => p - acceptProb μ p / g p) I := by
  have hanti := strictAntiOn_acceptProb hI hIc hd hg
  have hder := fun q (hq : q ∈ Ioo (0 : ℝ) 1) =>
    hasDerivAt_revenueCurve_of_surjOn_acceptProb hI hIc hd hg hsurj hq
  constructor
  · intro hconc x hx y hy hxy
    have hP := hconc.antitoneOn_deriv fun q hq => (hder q hq).2.2.differentiableAt
    obtain ⟨hx0, -, hx2⟩ := hasDerivAt_revenueCurve_of_hasDerivAt_acceptProb hI hIc hd hg hx
    obtain ⟨hy0, -, hy2⟩ := hasDerivAt_revenueCurve_of_hasDerivAt_acceptProb hI hIc hd hg hy
    have := hP (acceptProb_mem_Ioo_of_hasDerivAt hI hIc hd hg hy)
      (acceptProb_mem_Ioo_of_hasDerivAt hI hIc hd hg hx) (hanti.antitoneOn hx hy hxy)
    rwa [hx2.deriv, hy2.deriv] at this
  · intro hmono
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioo 0 1)
      (fun q hq => (hder q hq).2.2.continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun q hq => (hder q hq).2.2.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro q₁ hq₁ q₂ hq₂ h12
      obtain ⟨hI₁, hS₁, hd₁⟩ := hder q₁ hq₁
      obtain ⟨hI₂, hS₂, hd₂⟩ := hder q₂ hq₂
      rw [hd₁.deriv, hd₂.deriv]
      refine hmono hI₂ hI₁ ?_
      by_contra h
      push Not at h
      have := hanti hI₁ hI₂ h
      rw [hS₁, hS₂] at this
      linarith

end Survival

/-! ### A continuous positive density on `[a, b]` -/

section Compact

variable {a b : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma hasDerivAt_acceptProb_Icc (hgc : ContinuousOn g (Icc a b))
    (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) {p : ℝ} (hp : p ∈ Ioo a b) :
    HasDerivAt (acceptProb μ) (-g p) p := by
  have hint : IntervalIntegrable g MeasureTheory.volume a p :=
    (hgc.mono (Icc_subset_Icc_right hp.2.le)).intervalIntegrable_of_Icc hp.1.le
  have hcont : ContinuousAt g p := hgc.continuousAt (Icc_mem_nhds hp.1 hp.2)
  have hF := intervalIntegral.integral_hasDerivAt_right hint
    ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo p hp) hcont
  refine (hF.const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hp.1 hp.2] with x hx using hS x hx

omit [IsProbabilityMeasure μ] in
private lemma surj_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hf1 : ∫ t in a..b, g t = 1) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    ∀ q ∈ Ioo (0 : ℝ) 1, ∃ p ∈ Ioo a b, acceptProb μ p = q := by
  intro q hq
  have hcont : ContinuousOn (acceptProb μ) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := a) (b := b) (f := g) (by rw [uIcc_of_le hab.le]; exact hgc.integrableOn_Icc)
    rw [uIcc_of_le hab.le] at h
    exact (continuousOn_const.sub h).congr fun x hx => hS x hx
  have hSa : acceptProb μ a = 1 := by
    rw [hS a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same, sub_zero]
  have hSb : acceptProb μ b = 0 := by rw [hS b (right_mem_Icc.2 hab.le), hf1, sub_self]
  obtain ⟨p, hp, hpq⟩ := intermediate_value_Icc' hab.le hcont
    (show q ∈ Icc (acceptProb μ b) (acceptProb μ a) by rw [hSa, hSb]; exact Ioo_subset_Icc_self hq)
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_⟩, hpq⟩
  · rintro rfl; rw [hSa] at hpq; exact hq.2.ne hpq.symm
  · rintro rfl; rw [hSb] at hpq; exact hq.1.ne hpq

omit [IsProbabilityMeasure μ] in
private lemma eqOn_virtualValue (hf1 : ∫ t in a..b, g t = 1)
    (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    EqOn (SingleParameter.virtualValue g a b hf1) (fun p => p - acceptProb μ p / g p) (Ioo a b) :=
  fun p hp => by
    simp only [SingleParameter.virtualValue, hS p (Ioo_subset_Icc_self hp)]

/-- **The slope is the virtual value, compact case.** Let `μ` be a probability law and `g` a
function continuous on `[a, b]`, `a < b`, and positive on `(a, b)`, with `∫_a^b g = 1` and
acceptance probability `S(p) = 1 - ∫_a^p g` for `p ∈ [a, b]`. Then for every quantile
`q ∈ (0, 1)` the quantile price `v(q)` lies in `(a, b)`, sells with probability exactly `q`, and
the revenue curve has derivative `P'(q) = φ(v(q))`, where `φ` is Myerson's virtual value
`φ(p) = p - (1 - ∫_a^p g)/g(p)`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §2.3, state for regular laws that the virtual value at `r(q)/q` is the
right derivative of the revenue-quantile curve. The two-sided derivative from a density, without
assuming regularity, is proved here. Myerson, “Optimal auction design”, 1981, (5.1), for the
virtual value. -/
theorem hasDerivAt_revenueCurve_of_density_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ p ∈ Ioo a b, 0 < g p)
    (hf1 : ∫ t in a..b, g t = 1) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    quantilePrice μ q ∈ Ioo a b ∧ acceptProb μ (quantilePrice μ q) = q ∧
      HasDerivAt (revenueCurve μ)
        (SingleParameter.virtualValue g a b hf1 (quantilePrice μ q)) q := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_revenueCurve_of_surjOn_acceptProb isOpen_Ioo
    ordConnected_Ioo (fun p hp => hasDerivAt_acceptProb_Icc hgc hS hp) hg
    (surj_Icc hab hgc hf1 hS) hq
  refine ⟨h1, h2, ?_⟩
  rw [eqOn_virtualValue hf1 hS h1]
  exact h3

/-- Concavity on `(0, 1)`, compact case. -/
private theorem concaveOn_revenueCurve_iff_of_density_Icc (hab : a < b)
    (hgc : ContinuousOn g (Icc a b)) (hg : ∀ p ∈ Ioo a b, 0 < g p)
    (hf1 : ∫ t in a..b, g t = 1) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (revenueCurve μ) ↔
      MonotoneOn (SingleParameter.virtualValue g a b hf1) (Ioo a b) := by
  rw [concaveOn_revenueCurve_iff_of_hasDerivAt_acceptProb isOpen_Ioo ordConnected_Ioo
    (fun p hp => hasDerivAt_acceptProb_Icc hgc hS hp) hg (surj_Icc hab hgc hf1 hS)]
  exact (eqOn_virtualValue hf1 hS).congr_monotoneOn.symm

/-- Every price above `a` sells with probability less than `1`. -/
private lemma acceptProb_lt_one_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ p ∈ Ioo a b, 0 < g p) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t)
    {v : ℝ} (hv : a < v) : acceptProb μ v < 1 := by
  set u := min v ((a + b) / 2)
  have hu : u ∈ Ioo a b := ⟨lt_min hv (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have ht : (a + u) / 2 ∈ Ioo a b := ⟨by linarith [hu.1], by linarith [hu.1, hu.2]⟩
  have h := strictAntiOn_acceptProb isOpen_Ioo ordConnected_Ioo
    (fun p hp => hasDerivAt_acceptProb_Icc hgc hS hp) hg ht hu (by linarith [hu.1])
  linarith [acceptProb_antitone (μ := μ) (min_le_left v ((a + b) / 2)),
    acceptProb_le_one (μ := μ) ((a + u) / 2)]

/-- **Quantile one and the left limit.** Let μ be a probability law, `a < b`, and `g` continuous
on `[a, b]` and positive on `(a, b)`. Assume its integral from `a` to `b` is one and the
inclusive survival probability satisfies `S(p) = 1 - ∫ₐᵖ g` for `p ∈ [a, b]`. The price at `q
= 1` is `a`, the raw revenue there equals `a`, and the curve tends to `a` from the left. The
lower endpoint `a` may be negative. No derivative at `1` is asserted.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §§2.2–2.3, as background on virtual values and the revenue-quantile curve.
The paper does not state this endpoint identification; it is proved here. -/
theorem revenueCurve_one_of_density_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ p ∈ Ioo a b, 0 < g p)
    (hf1 : ∫ t in a..b, g t = 1) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    quantilePrice μ 1 = a ∧ revenueCurve μ 1 = a ∧ Tendsto (revenueCurve μ) (𝓝[<] 1) (𝓝 a) := by
  have hSa : acceptProb μ a = 1 := by
    rw [hS a (left_mem_Icc.2 hab.le), intervalIntegral.integral_same, sub_zero]
  have hq1 : quantilePrice μ 1 = a := by
    have h : {v | (1 : ℝ) ≤ acceptProb μ v} = Iic a := by
      ext v
      simp only [mem_ofPred_eq, mem_Iic]
      constructor
      · intro h
        by_contra hv
        exact absurd h (not_le.2 (acceptProb_lt_one_Icc hab hgc hg hS (lt_of_not_ge hv)))
      · exact fun hv => hSa ▸ acceptProb_antitone hv
    rw [quantilePrice, h, csSup_Iic]
  have hv : Tendsto (quantilePrice μ) (𝓝[<] 1) (𝓝 a) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
      exact hc.trans (hasDerivAt_revenueCurve_of_density_Icc hab hgc hg hf1 hS hq).1.1
    · have ht : a < min ((a + c) / 2) ((a + b) / 2) := lt_min (by linarith) (by linarith)
      have htc : min ((a + c) / 2) ((a + b) / 2) < c := (min_le_left _ _).trans_lt (by linarith)
      filter_upwards [Ioo_mem_nhdsLT (acceptProb_lt_one_Icc hab hgc hg hS ht)] with q hq
      have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨(acceptProb_nonneg _).trans_lt hq.1, hq.2⟩
      obtain ⟨-, h2, -⟩ := hasDerivAt_revenueCurve_of_density_Icc hab hgc hg hf1 hS hq01
      by_contra h
      push Not at h
      have := acceptProb_antitone (μ := μ) (htc.le.trans h)
      rw [h2] at this
      linarith [hq.1]
  refine ⟨hq1, by rw [revenueCurve, hq1, one_mul], ?_⟩
  have h := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))).mul hv
  rw [one_mul] at h
  exact h

/-- **Regularity and virtual values, compact case.** Let μ be a probability law, `a < b`, and `g`
continuous on `[a, b]` and positive on `(a, b)`. Assume its integral from `a` to `b` is one and
the inclusive survival probability satisfies `S(p) = 1 - ∫ₐᵖ g` for `p ∈ [a, b]`. The law is
regular, that is, its raw revenue curve is concave on `(0, 1]`, if and only if the virtual value
`p ↦ p - S(p)/g(p)` is nondecreasing on `(a, b)`. With the half-line case, this is
Proposition 5.3 of Unit 5 of the repository's course on simple versus optimal mechanisms.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §§2.2–2.3, define regularity by a nondecreasing virtual value and state,
as a standard fact, that it is equivalent to a continuous concave revenue-quantile curve on
`[0, 1]`. The equivalence for a density on an interval, with concavity on `(0, 1]`, is proved here.
-/
theorem isRegular_iff_of_density_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ p ∈ Ioo a b, 0 < g p)
    (hf1 : ∫ t in a..b, g t = 1) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    IsRegular μ ↔ MonotoneOn (SingleParameter.virtualValue g a b hf1) (Ioo a b) := by
  rw [IsRegular, ← concaveOn_revenueCurve_iff_of_density_Icc hab hgc hg hf1 hS]
  refine ⟨fun h => h.subset Ioo_subset_Ioc_self (convex_Ioo 0 1), fun h => concaveOn_Ioc_of_Ioo h
    (fun q hq =>
      (hasDerivAt_revenueCurve_of_density_Icc hab hgc hg hf1 hS hq).2.2.differentiableAt) ?_⟩
  obtain ⟨-, h1, h2⟩ := revenueCurve_one_of_density_Icc hab hgc hg hf1 hS
  rw [h1]
  exact h2

/-- **A nondecreasing hazard implies regularity.** Let μ be a probability law, `a < b`, and `g`
continuous on `[a, b]` and positive on `(a, b)`. Assume its integral from `a` to `b` is one
and the inclusive survival probability satisfies `S(p) = 1 - ∫ₐᵖ g` for `p ∈ [a, b]`. If `p ↦
g(p)/S(p)` is nondecreasing on `(a, b)`, the raw revenue curve is concave on `(0, 1]`. This
implication does not assume or prove a converse.

Source: Hartline and Roughgarden, “Simple versus Optimal Mechanisms”, EC 2009, §2, for
monotone hazard rates and regularity. -/
theorem isRegular_of_monotoneOn_hazard_Icc (hab : a < b) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ p ∈ Ioo a b, 0 < g p)
    (hf1 : ∫ t in a..b, g t = 1) (hS : ∀ p ∈ Icc a b, acceptProb μ p = 1 - ∫ t in a..p, g t)
    (hmono : MonotoneOn (fun t => g t / (1 - ∫ u in a..t, g u)) (Ioo a b)) : IsRegular μ := by
  refine (isRegular_iff_of_density_Icc hab hgc hg hf1 hS).2 ?_
  refine (SingleParameter.strictMonoOn_virtualValue_of_monotoneOn_hazard hf1 hg
    (fun t ht => ?_) hmono).monotoneOn
  rw [← hS t (Ioo_subset_Icc_self ht)]
  exact (acceptProb_mem_Ioo_of_hasDerivAt isOpen_Ioo ordConnected_Ioo
    (fun p hp => hasDerivAt_acceptProb_Icc hgc hS hp) hg ht).1

end Compact

/-! ### A continuous positive density on `[a, ∞)` -/

section HalfLine

variable {a : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma hasDerivAt_acceptProb_Ici (hgc : ContinuousOn g (Ici a))
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t) {p : ℝ} (hp : p ∈ Ioi a) :
    HasDerivAt (acceptProb μ) (-g p) p := by
  have hint : IntervalIntegrable g MeasureTheory.volume a p :=
    (hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (le_of_lt hp)
  have hcont : ContinuousAt g p := hgc.continuousAt (Ici_mem_nhds hp)
  have hF := intervalIntegral.integral_hasDerivAt_right hint
    ((hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi p hp) hcont
  refine (hF.const_sub 1).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with x hx using hS x (le_of_lt hx)

/-- For a probability law, high prices sell with small probability. -/
private lemma exists_acceptProb_lt {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ B, acceptProb μ B < q := by
  have h := tendsto_measure_Iic_atTop μ
  rw [measure_univ] at h
  obtain ⟨x, hx⟩ := (h.eventually (lt_mem_nhds (show ENNReal.ofReal (1 - q) < 1 from
    ENNReal.ofReal_lt_one.2 (by linarith)))).exists
  refine ⟨x + 1, ?_⟩
  have hsub : Iic x ⊆ (Ici (x + 1))ᶜ := fun y hy => by
    simp only [mem_compl_iff, mem_Ici, not_le]; linarith [mem_Iic.1 hy]
  have h1 : μ.real (Iic x) ≤ 1 - acceptProb μ (x + 1) := by
    calc μ.real (Iic x) ≤ μ.real (Ici (x + 1))ᶜ := measureReal_mono hsub
      _ = 1 - acceptProb μ (x + 1) := by
        rw [measureReal_compl measurableSet_Ici, probReal_univ]; rfl
  have h2 : 1 - q < μ.real (Iic x) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)).1 hx
  linarith

private lemma surj_Ici (hgc : ContinuousOn g (Ici a))
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    ∀ q ∈ Ioo (0 : ℝ) 1, ∃ p ∈ Ioi a, acceptProb μ p = q := by
  intro q hq
  obtain ⟨B, hB⟩ := exists_acceptProb_lt (μ := μ) hq.1 hq.2
  have hSa : acceptProb μ a = 1 := by
    rw [hS a self_mem_Ici, intervalIntegral.integral_same, sub_zero]
  set B' := max B (a + 1)
  have hB' : acceptProb μ B' < q := (acceptProb_antitone (le_max_left _ _)).trans_lt hB
  have hab : a ≤ B' := (by linarith : a ≤ a + 1).trans (le_max_right _ _)
  have hcont : ContinuousOn (acceptProb μ) (Icc a B') := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
      (a := a) (b := B') (f := g) (by
        rw [uIcc_of_le hab]; exact (hgc.mono Icc_subset_Ici_self).integrableOn_Icc)
    rw [uIcc_of_le hab] at h
    exact (continuousOn_const.sub h).congr fun x hx => hS x hx.1
  obtain ⟨p, hp, hpq⟩ := intermediate_value_Icc' hab hcont
    (show q ∈ Icc (acceptProb μ B') (acceptProb μ a) by rw [hSa]; exact ⟨hB'.le, hq.2.le⟩)
  refine ⟨p, lt_of_le_of_ne hp.1 ?_, hpq⟩
  rintro rfl
  rw [hSa] at hpq
  exact hq.2.ne hpq.symm

/-- **The slope is the virtual value, half-line case.** Let `μ` be a probability law and `g` a
function continuous on `[a, ∞)` and positive on `(a, ∞)`, with acceptance probability
`S(p) = 1 - ∫_a^p g` for `p ≥ a`. No moment of `μ` is assumed. Then for every quantile
`q ∈ (0, 1)` the quantile price `v(q)` exceeds `a`, sells with probability exactly `q`, and the
revenue curve has derivative `P'(q) = v(q) - (1 - ∫_a^{v(q)} g) / g(v(q))`, Myerson's virtual
value at `v(q)`.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §2.3, state for regular laws that the virtual value at `r(q)/q` is the
right derivative of the revenue-quantile curve. The two-sided derivative from a density, without
assuming regularity, is proved here. Myerson, “Optimal auction design”, 1981, (5.1), for the
virtual value. -/
theorem hasDerivAt_revenueCurve_of_density_Ici (hgc : ContinuousOn g (Ici a))
    (hg : ∀ p ∈ Ioi a, 0 < g p)
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t) {q : ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    a < quantilePrice μ q ∧ acceptProb μ (quantilePrice μ q) = q ∧
      HasDerivAt (revenueCurve μ)
        (quantilePrice μ q - (1 - ∫ t in a..quantilePrice μ q, g t) / g (quantilePrice μ q)) q := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_revenueCurve_of_surjOn_acceptProb isOpen_Ioi
    ordConnected_Ioi (fun p hp => hasDerivAt_acceptProb_Ici hgc hS hp) hg (surj_Ici hgc hS) hq
  refine ⟨h1, h2, ?_⟩
  rw [← hS _ (le_of_lt h1)]
  exact h3

/-- Concavity on `(0, 1)`, half-line case. -/
private theorem concaveOn_revenueCurve_iff_of_density_Ici (hgc : ContinuousOn g (Ici a))
    (hg : ∀ p ∈ Ioi a, 0 < g p)
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (revenueCurve μ) ↔
      MonotoneOn (fun p => p - (1 - ∫ t in a..p, g t) / g p) (Ioi a) := by
  rw [concaveOn_revenueCurve_iff_of_hasDerivAt_acceptProb isOpen_Ioi ordConnected_Ioi
    (fun p hp => hasDerivAt_acceptProb_Ici hgc hS hp) hg (surj_Ici hgc hS)]
  refine EqOn.congr_monotoneOn fun p hp => ?_
  simp only [hS p (le_of_lt hp)]

private lemma acceptProb_lt_one_Ici (hgc : ContinuousOn g (Ici a))
    (hg : ∀ p ∈ Ioi a, 0 < g p)
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t)
    {v : ℝ} (hv : a < v) : acceptProb μ v < 1 := by
  have ht : (a + v) / 2 ∈ Ioi a := by simp only [mem_Ioi]; linarith
  have h := strictAntiOn_acceptProb isOpen_Ioi ordConnected_Ioi
    (fun p hp => hasDerivAt_acceptProb_Ici hgc hS hp) hg ht (show v ∈ Ioi a from hv)
    (by linarith)
  linarith [acceptProb_le_one (μ := μ) ((a + v) / 2)]

/-- **Quantile one and the left limit.** Let μ be a probability law and `g` continuous on `[a,
∞)` and positive on `(a, ∞)`, with inclusive survival probability `S(p) = 1 - ∫ₐᵖ g` for all
`p ≥ a`. No moment hypothesis is required. The price at `q = 1` is `a`, the raw revenue there
equals `a`, and the curve tends to `a` from the left. The lower endpoint `a` may be negative.
No derivative at `1` is asserted.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §§2.2–2.3, as background on virtual values and the revenue-quantile curve.
The paper does not state this endpoint identification; it is proved here. -/
theorem revenueCurve_one_of_density_Ici (hgc : ContinuousOn g (Ici a))
    (hg : ∀ p ∈ Ioi a, 0 < g p)
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    quantilePrice μ 1 = a ∧ revenueCurve μ 1 = a ∧ Tendsto (revenueCurve μ) (𝓝[<] 1) (𝓝 a) := by
  have hSa : acceptProb μ a = 1 := by
    rw [hS a self_mem_Ici, intervalIntegral.integral_same, sub_zero]
  have hq1 : quantilePrice μ 1 = a := by
    have h : {v | (1 : ℝ) ≤ acceptProb μ v} = Iic a := by
      ext v
      simp only [mem_ofPred_eq, mem_Iic]
      constructor
      · intro h
        by_contra hv
        exact absurd h (not_le.2 (acceptProb_lt_one_Ici hgc hg hS (lt_of_not_ge hv)))
      · exact fun hv => hSa ▸ acceptProb_antitone hv
    rw [quantilePrice, h, csSup_Iic]
  have hv : Tendsto (quantilePrice μ) (𝓝[<] 1) (𝓝 a) := by
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with q hq
      exact hc.trans (hasDerivAt_revenueCurve_of_density_Ici hgc hg hS hq).1
    · have ht : a < (a + c) / 2 := by linarith
      filter_upwards [Ioo_mem_nhdsLT (acceptProb_lt_one_Ici hgc hg hS ht)] with q hq
      have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨(acceptProb_nonneg _).trans_lt hq.1, hq.2⟩
      obtain ⟨-, h2, -⟩ := hasDerivAt_revenueCurve_of_density_Ici hgc hg hS hq01
      by_contra h
      push Not at h
      have := acceptProb_antitone (μ := μ) ((show (a + c) / 2 ≤ c by linarith).trans h)
      rw [h2] at this
      linarith [hq.1]
  refine ⟨hq1, by rw [revenueCurve, hq1, one_mul], ?_⟩
  have h := (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (1 : ℝ)))).mul hv
  rw [one_mul] at h
  exact h

/-- **Regularity and virtual values, half-line case.** Let μ be a probability law and `g`
continuous on `[a, ∞)` and positive on `(a, ∞)`, with inclusive survival probability
`S(p) = 1 - ∫ₐᵖ g` for all `p ≥ a`. No moment hypothesis is required. The law is regular, that
is, its raw revenue curve is concave on `(0, 1]`, if and only if the virtual value
`p ↦ p - S(p)/g(p)` is nondecreasing on `(a, ∞)`. With the compact case, this is Proposition 5.3
of Unit 5 of the repository's course on simple versus optimal mechanisms.

Source: Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing”
(arXiv:1811.00763v1), §§2.2–2.3, define regularity by a nondecreasing virtual value and state,
as a standard fact, that it is equivalent to a continuous concave revenue-quantile curve on
`[0, 1]`. The equivalence for a density on an interval, with concavity on `(0, 1]`, is proved here.
-/
theorem isRegular_iff_of_density_Ici (hgc : ContinuousOn g (Ici a))
    (hg : ∀ p ∈ Ioi a, 0 < g p)
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t) :
    IsRegular μ ↔ MonotoneOn (fun p => p - (1 - ∫ t in a..p, g t) / g p) (Ioi a) := by
  rw [IsRegular, ← concaveOn_revenueCurve_iff_of_density_Ici hgc hg hS]
  refine ⟨fun h => h.subset Ioo_subset_Ioc_self (convex_Ioo 0 1), fun h => concaveOn_Ioc_of_Ioo h
    (fun q hq => (hasDerivAt_revenueCurve_of_density_Ici hgc hg hS hq).2.2.differentiableAt) ?_⟩
  obtain ⟨-, h1, h2⟩ := revenueCurve_one_of_density_Ici hgc hg hS
  rw [h1]
  exact h2

/-- **A nondecreasing hazard implies regularity.** Let μ be a probability law and `g` continuous
on `[a, ∞)` and positive on `(a, ∞)`, with inclusive survival probability `S(p) = 1 - ∫ₐᵖ g`
for all `p ≥ a`. No moment hypothesis is required. If `p ↦ g(p)/S(p)` is nondecreasing on
`(a, ∞)`, the raw revenue curve is concave on `(0, 1]`. This implication does not assume or
prove a converse.

Source: Hartline and Roughgarden, “Simple versus Optimal Mechanisms”, EC 2009, §2, for
monotone hazard rates and regularity. -/
theorem isRegular_of_monotoneOn_hazard_Ici (hgc : ContinuousOn g (Ici a))
    (hg : ∀ p ∈ Ioi a, 0 < g p)
    (hS : ∀ p ∈ Ici a, acceptProb μ p = 1 - ∫ t in a..p, g t)
    (hmono : MonotoneOn (fun t => g t / (1 - ∫ u in a..t, g u)) (Ioi a)) : IsRegular μ := by
  refine (isRegular_iff_of_density_Ici hgc hg hS).2 fun x hx y hy hxy => ?_
  have hsx : 0 < 1 - ∫ u in a..x, g u := by
    rw [← hS x (le_of_lt hx)]
    exact (acceptProb_mem_Ioo_of_hasDerivAt isOpen_Ioi ordConnected_Ioi
      (fun p hp => hasDerivAt_acceptProb_Ici hgc hS hp) hg hx).1
  have h := inv_anti₀ (div_pos (hg x hx) hsx) (hmono hx hy hxy)
  simp only [inv_div] at h
  simp only
  linarith

end HalfLine

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
