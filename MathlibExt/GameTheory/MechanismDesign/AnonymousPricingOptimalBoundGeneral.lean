/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingQuarter
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralAuction

/-! # Optimal revenue is at most four times anonymous pricing, arbitrary regular laws

Finitely many bidders have independent values with arbitrary, possibly different, probability
laws `ν i` on `[0, ∞)` (`ν i (Iio 0) = 0`): atoms, unbounded support and laws without a finite
mean are allowed. No curve, density or majorant is supplied.

## Raw regularity versus discrete interpolation

Regularity is `IsRegular (ν i)`: the *raw* price-posting curve
`q ↦ q * quantilePrice (ν i) q`, where `quantilePrice` is the largest price accepted with
probability at least `q` (ties accepting), is concave on `(0, 1]`. For a law supported on
finitely many points the raw curve is linear on each quantile interval between consecutive
points and drops at the knots in general (a law with finitely many atoms and a continuous part
need not have linear pieces). It is not the piecewise-linear interpolation of the knot revenues
that is used to call a discrete law regular (compare `FiniteValuePrior.IsRevenueCurve` in
`IronedVirtualValuation`). A discrete law can be regular in the interpolated sense without being
`IsRegular`: two equally likely values `1` and `2` have knot revenues `1` at `q = 1/2` and `1` at
`q = 1`, so the interpolation `min (2 q) 1` is concave, but the raw curve is `q` on `(1/2, 1]`,
below that chord. Such laws are not covered by the theorems below. Point masses are `IsRegular`
(their raw curve is linear).

## Mechanisms, reports and integrability

A mechanism is a measurable allocation rule `p` with `p t i ∈ [0, 1]` and `∑ i, p t i ≤ 1` at
every profile, and a payment rule `x`. Its interim rules (`interimAlloc`, `interimPayment` of
`VirtualWelfare`) at a report `s` are Bochner integrals under `Measure.pi ν` of the *report
slices* `t ↦ p (update t i s) i` and `t ↦ x (update t i s) i`. Reports and types range over all
of `[0, ∞)`: incentive compatibility is required on every `[0, b]`
(`∀ b, IsIncentiveCompatibleOn … 0 b`), and interim individual rationality at type `0`. Reports
off the support of `ν i` are legal.

Two integrability notions enter.

* *Joint*: `hx`, each payment `t ↦ x t i` is Bochner integrable under `Measure.pi ν`. This is what
  the revenue `∫ ∑ i, x t i` and the proof need.
* *Slice*: `HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0)`, the payment slice at
  every legal report is integrable. Joint integrability controls slices only at `ν i`-almost every
  report (by Fubini; not used here), so in particular not at reports off the support. Where a
  slice is not integrable its Bochner integral is `0` by convention, and `hIC`, `hIR` constrain
  that value rather than an expectation. Allocation slices are always integrable
  (`integrable_allocSlice`).

The main theorems assume joint integrability only and hold as stated. The `…_of_slices`
corollaries add slice integrability at every legal report; under it `hIC` and `hIR` are the
genuine Bayesian incentive and participation constraints, which is the intended mechanism
reading.

## Result

Expected revenue is at most `4 * A` for every bound `A` on the expected receipt of every
nonnegative common price, and at most four times the anonymous-pricing benchmark, the real
supremum `sSup {∫ anonymousReceipt r ∂(Measure.pi ν) | 0 ≤ r}` over actual posted prices. That
set is nonempty and bounded above for these laws
(`bddAbove_expectedAnonymousRevenue_of_isRegular`), so the supremum is its least upper bound, not
the `0` that `sSup` returns for an unbounded set; it need not be attained.

The ex ante step is `ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_raw`. Its two side
conditions are discharged here: concavity of the raw curve on `[0, 1]`
(`concaveOn_Icc_of_concaveOn_Ioc`, no right limit at `0` is needed) and boundedness of the ex
ante program (from the threshold/chord bound).

Source: S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis and Y. Yuan, “Optimal auctions vs.
anonymous pricing”, arXiv:1507.02615v1 (2015); *Games and Economic Behavior* 118 (2019).
Their Theorem 1.1 shows that for independent regular values the worst-case ratio of ex ante
relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, evaluated
numerically as `e ≈ 2.718`, and the introduction derives the same factor for the optimal auction
against anonymous pricing. Their worst cases are triangular distributions with a top atom, and
they do not claim that factor is sharp for the optimal auction itself. The constant four here
comes from a coarse threshold/chord argument.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section ReportSlices

variable {ι : Type*} [DecidableEq ι]

/-- **Report-slice integrability.** For every bidder `i` and every report `s ∈ S i`, the slice
`t ↦ y (update t i s) i` is Bochner integrable under the measure `μ`, which need not be finite or
normalized. When `μ` is a probability law and `y` is a payment rule, `interimPayment μ y i s` is
then the expected payment of bidder `i` with report `s`, the others' types drawn from `μ`. -/
def HasIntegrableReportSlices (μ : Measure (ι → ℝ)) (y : (ι → ℝ) → ι → ℝ) (S : ι → Set ℝ) :
    Prop :=
  ∀ i, ∀ s ∈ S i, Integrable (fun t => y (Function.update t i s) i) μ

/-- A measurable, bounded rule has integrable slices at every report under a finite measure. -/
theorem integrable_reportSlice_of_bounded {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {y : (ι → ℝ) → ι → ℝ} {i : ι} (hy : Measurable fun t => y t i) {C : ℝ}
    (hC : ∀ t, |y t i| ≤ C) (s : ℝ) :
    Integrable (fun t => y (Function.update t i s) i) μ :=
  Integrable.of_bound
    ((hy.comp (measurable_update' (a := i) |>.comp
      (measurable_id.prodMk measurable_const))).aestronglyMeasurable) C
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hC _)

/-- Measurable bounded payments have integrable report slices on any set of reports. -/
theorem hasIntegrableReportSlices_of_bounded {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {y : (ι → ℝ) → ι → ℝ} (hy : ∀ i, Measurable fun t => y t i) {C : ℝ}
    (hC : ∀ t i, |y t i| ≤ C) (S : ι → Set ℝ) : HasIntegrableReportSlices μ y S :=
  fun i s _ => integrable_reportSlice_of_bounded (hy i) (fun t => hC t i) s

/-- Allocation slices are always integrable: allocation probabilities are measurable and lie in
`[0, 1]`. -/
theorem integrable_allocSlice {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    {p : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (i : ι) (s : ℝ) :
    Integrable (fun t => p (Function.update t i s) i) μ :=
  integrable_reportSlice_of_bounded (hpm i) (C := 1)
    (fun t => abs_le.2 ⟨by linarith [(hp t i).1], (hp t i).2⟩) s

end ReportSlices

/-- A function concave on `(0, 1]`, nonnegative there and `0` at `0`, is concave on
`[0, 1]`. The step `b * g y ≤ g (b * y)` is a limit of chords from points `ε ↓ 0`. -/
theorem concaveOn_Icc_of_concaveOn_Ioc {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hg0 : g 0 = 0) (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
  have key : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, b * g y ≤ g (b * y) := by
    intro y hy b hb
    rcases eq_or_lt_of_le hb.1 with h0 | h0
    · rw [← h0, zero_mul, zero_mul, hg0]
    rcases eq_or_lt_of_le hb.2 with h1 | h1
    · rw [h1, one_mul, one_mul]
    have hby : 0 < b * y := mul_pos h0 hy.1
    have hby1 : b * y < y := by nlinarith [hy.1]
    have hchord : ∀ ε ∈ Ioo 0 (b * y), (b * y - ε) * g y ≤ (y - ε) * g (b * y) := by
      intro ε hε
      have hye : 0 < y - ε := by linarith [hε.2]
      have hl : 0 ≤ (y - b * y) / (y - ε) := div_nonneg (by linarith) hye.le
      have hr : 0 ≤ (b * y - ε) / (y - ε) := div_nonneg (by linarith [hε.2]) hye.le
      have hne : y - ε ≠ 0 := hye.ne'
      have hs : (y - b * y) / (y - ε) + (b * y - ε) / (y - ε) = 1 := by
        rw [← add_div, div_eq_one_iff_eq hne]
        ring
      have hc := hg.2 (show ε ∈ Ioc (0 : ℝ) 1 from ⟨hε.1, by linarith [hε.2, hy.2]⟩) hy hl hr hs
      have hpt : ((y - b * y) / (y - ε)) • ε + ((b * y - ε) / (y - ε)) • y = b * y := by
        simp only [smul_eq_mul]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
        ring
      rw [hpt] at hc
      simp only [smul_eq_mul] at hc
      have hge := hnn ε ⟨hε.1, by linarith [hε.2, hy.2]⟩
      have h2 : (b * y - ε) / (y - ε) * g y ≤ g (b * y) := by nlinarith [mul_nonneg hl hge]
      have h3 : (b * y - ε) * g y = (y - ε) * ((b * y - ε) / (y - ε) * g y) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hne]
      rw [h3]
      exact mul_le_mul_of_nonneg_left h2 hye.le
    have hf : Tendsto (fun ε => (b * y - ε) * g y - (y - ε) * g (b * y)) (𝓝[>] 0)
        (𝓝 ((b * y - 0) * g y - (y - 0) * g (b * y))) := by
      have hc : Continuous (fun ε : ℝ => (b * y - ε) * g y - (y - ε) * g (b * y)) := by
        fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] 0, (b * y - ε) * g y - (y - ε) * g (b * y) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hby] with ε hε
      linarith [hchord ε hε]
    have hlim := le_of_tendsto hf hev
    simp only [sub_zero] at hlim
    nlinarith [hy.1]
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0 <;> rcases eq_or_lt_of_le hy.1 with hy0 | hy0
  · rw [← hx0, ← hy0, hg0]
    simp [hg0]
  · rw [← hx0]
    simp only [hg0, mul_zero, zero_add]
    exact key y ⟨hy0, hy.2⟩ t ⟨ht, by linarith⟩
  · rw [← hy0]
    simp only [hg0, mul_zero, add_zero]
    exact key x ⟨hx0, hx.2⟩ s ⟨hs, by linarith⟩
  · simpa only [smul_eq_mul] using hg.2 ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ hs ht hst

/-- Union bound for independent refusals: `1 - ∏ (1 - t i) ≤ ∑ t i` for `t i ∈ [0, 1]`. -/
theorem one_sub_prod_one_sub_le_sum {ι : Type*} (s : Finset ι) {t : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ t i) (h1 : ∀ i ∈ s, t i ≤ 1) :
    1 - ∏ i ∈ s, (1 - t i) ≤ ∑ i ∈ s, t i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - t i) := Finset.prod_nonneg (fun i hi => by
      linarith [h1 i (Finset.mem_insert_of_mem hi)])
    have hP1 : ∏ i ∈ s, (1 - t i) ≤ 1 := Finset.prod_le_one₀
      (fun i hi => by linarith [h1 i (Finset.mem_insert_of_mem hi)])
      (fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)])
    have htj := h0 j (Finset.mem_insert_self j s)
    nlinarith [mul_le_mul_of_nonneg_left hP1 htj]

/-- A nonnegative concave function on `[0, 1]` is at most twice its value at `1/2`. -/
theorem le_two_mul_half_of_concaveOn {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g t ≤ 2 * g (1 / 2) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases le_or_gt t (1 / 2) with h | h
  · have h1t : 0 < 1 - t := by linarith
    have hl : 0 ≤ 1 / (2 * (1 - t)) := by positivity
    have hr : 0 ≤ (1 - 2 * t) / (2 * (1 - t)) := div_nonneg (by linarith) (by positivity)
    have hs : 1 / (2 * (1 - t)) + (1 - 2 * t) / (2 * (1 - t)) = 1 := by
      rw [← add_div, div_eq_one_iff_eq (by positivity)]
      ring
    have hc := hg.2 ht ⟨zero_le_one, le_rfl⟩ hl hr hs
    have hpt : (1 / (2 * (1 - t))) • t + ((1 - 2 * t) / (2 * (1 - t))) • (1 : ℝ) = 1 / 2 := by
      simp only [smul_eq_mul, mul_one]
      rw [div_mul_eq_mul_div, one_mul, ← add_div, div_eq_iff (by positivity)]
      ring
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have hg1 := hnn 1 ⟨zero_le_one, le_rfl⟩
    have h2 : 1 / (2 * (1 - t)) * g t ≤ g (1 / 2) := by nlinarith [mul_nonneg hr hg1]
    have h3 : g t = 2 * (1 - t) * (1 / (2 * (1 - t)) * g t) := by
      field_simp
    calc g t = 2 * (1 - t) * (1 / (2 * (1 - t)) * g t) := h3
      _ ≤ 2 * (1 - t) * g (1 / 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ 2 * g (1 / 2) := by nlinarith [mul_nonneg ht.1 (hnn (1 / 2) hhalf)]
  · have ht0 : 0 < t := by linarith
    have hl : 0 ≤ 1 / (2 * t) := by positivity
    have hr : 0 ≤ 1 - 1 / (2 * t) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    have hs : 1 / (2 * t) + (1 - 1 / (2 * t)) = 1 := by ring
    have hc := hg.2 ht ⟨le_rfl, zero_le_one⟩ hl hr hs
    have hpt : (1 / (2 * t)) • t + (1 - 1 / (2 * t)) • (0 : ℝ) = 1 / 2 := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp
    rw [hpt] at hc
    simp only [smul_eq_mul] at hc
    have hg0 := hnn 0 ⟨le_rfl, zero_le_one⟩
    have h2 : 1 / (2 * t) * g t ≤ g (1 / 2) := by nlinarith [mul_nonneg hr hg0]
    have h3 : g t = 2 * t * (1 / (2 * t) * g t) := by
      field_simp
    calc g t = 2 * t * (1 / (2 * t) * g t) := h3
      _ ≤ 2 * t * g (1 / 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ 2 * g (1 / 2) := by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (hnn (1 / 2) hhalf)]

section Curve

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem revenueCurve_nonneg (h0 : μ (Iio 0) = 0) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    0 ≤ revenueCurve μ q := by
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [← h, revenueCurve, zero_mul]
  · exact mul_nonneg hq.1 (quantilePrice_nonneg h0 h hq.2)

/-- For a probability law on `[0, ∞)` that is `IsRegular`, the raw revenue curve is concave on
the closed interval `[0, 1]`. -/
theorem IsRegular.concaveOn_Icc (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (revenueCurve μ) :=
  concaveOn_Icc_of_concaveOn_Ioc hreg (by simp [revenueCurve])
    (fun q hq => revenueCurve_nonneg h0 (Ioc_subset_Icc_self hq))

/-- For a probability law `μ` and any price `r`, the receipt `r * acceptProb μ r` of posting `r`
to one buyer is at most the raw revenue curve at the acceptance probability of `r`. -/
theorem mul_acceptProb_le_revenueCurve {r : ℝ} :
    r * acceptProb μ r ≤ revenueCurve μ (acceptProb μ r) := by
  rcases eq_or_lt_of_le (acceptProb_nonneg (μ := μ) r) with h | h
  · rw [← h, mul_zero, revenueCurve, zero_mul]
  · rw [revenueCurve, mul_comm r]
    exact mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_setOf_le_acceptProb h) (show acceptProb μ r ≤ acceptProb μ r from le_rfl))
      h.le

end Curve

variable {ι : Type*} [Fintype ι]

/-- **The anonymous-pricing receipts are bounded above.** For finitely many independent value
laws `ν i`, probability laws on `[0, ∞)` with concave raw quantile-revenue curves on `(0, 1]`
(`IsRegular`), the expected receipts `∫ anonymousReceipt r ∂(Measure.pi ν)` of the nonnegative
common prices `r` form a set that is bounded above. -/
theorem bddAbove_expectedAnonymousRevenue_of_isRegular (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i)) :
    BddAbove ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν) '' Ici 0) := by
  refine ⟨∑ i, 2 * revenueCurve (ν i) (1 / 2), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  change ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ _
  rw [expectedAnonymousRevenue_eq]
  have hprod : ∏ i, (ν i).real (Iio r) = ∏ i, (1 - acceptProb (ν i) r) :=
    Finset.prod_congr rfl (fun i _ => real_Iio_eq_one_sub_acceptProb r)
  rw [hprod]
  have hunion := one_sub_prod_one_sub_le_sum (Finset.univ : Finset ι)
    (t := fun i => acceptProb (ν i) r) (fun i _ => acceptProb_nonneg r)
    (fun i _ => acceptProb_le_one r)
  calc r * (1 - ∏ i, (1 - acceptProb (ν i) r))
      ≤ r * ∑ i, acceptProb (ν i) r := mul_le_mul_of_nonneg_left hunion (mem_Ici.1 hr)
    _ = ∑ i, r * acceptProb (ν i) r := Finset.mul_sum _ _ _
    _ ≤ ∑ i, 2 * revenueCurve (ν i) (1 / 2) := Finset.sum_le_sum (fun i _ =>
        mul_acceptProb_le_revenueCurve.trans (le_two_mul_half_of_concaveOn
          ((hreg i).concaveOn_Icc (h0 i)) (fun x hx => revenueCurve_nonneg (h0 i) hx)
          ⟨acceptProb_nonneg r, acceptProb_le_one r⟩))

variable [DecidableEq ι]

/-- **Revenue at most four times any bound on anonymous-pricing receipts.** For finitely many
independent value laws `ν i`, probability laws on `[0, ∞)` with concave raw quantile-revenue curves
on `(0, 1]` (`IsRegular`), consider a mechanism with a measurable allocation rule `p` that is ex
post feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under `Measure.pi ν`, interim rules that are incentive compatible for all types and
reports in `[0, ∞)`, and nonnegative interim utility at type `0`. The interim payment at a report is
the Bochner integral of its payment slice, `0` by convention where that slice is not integrable, so
`hIC` and `hIR` constrain that value at such reports. If `A` bounds the expected receipt of every
nonnegative common price, the expected revenue of the mechanism is at most `4 * A`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1: for independent regular values, the worst-case ratio of ex ante
relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which the authors
evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction revenue is at
most that factor times optimal anonymous-pricing revenue. Their worst cases are triangular
distributions with an atom at the top value, and they do not claim the factor is sharp for the
optimal auction against anonymous pricing. The result here is a coarser factor four. -/
theorem integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) {A : ℝ}
    (hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ A) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 4 * A := by
  have hle : ∀ y ∈ ExAnteRelaxation.exAnteValues
      (fun i q => q * sSup {v | q ≤ (ν i).real (Ici v)}), y ≤ 4 * A := by
    rintro _ ⟨q, ⟨hq0, hq⟩, rfl⟩
    exact exAnteObjective_le_four_mul_of_expectedAnonymousRevenue_le ν h0 hreg hq0 hq hA
  exact (ExAnteRelaxation.integral_sum_payment_le_exAnteRevenue_raw ν h0 hpm hp hfeas hx hIC hIR
    (fun i => (hreg i).concaveOn_Icc (h0 i)) ⟨4 * A, hle⟩).trans
    (csSup_le (ExAnteRelaxation.exAnteValues_nonempty _) hle)

/-- **Revenue at most four times the anonymous-pricing benchmark.** For finitely many independent
value laws `ν i`, probability laws on `[0, ∞)` with concave raw quantile-revenue curves on `(0, 1]`
(`IsRegular`), consider a mechanism with a measurable allocation rule `p` that is ex post feasible
at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly integrable
under `Measure.pi ν`, interim rules that are incentive compatible for all types and reports in `[0,
∞)`, and nonnegative interim utility at type `0`. The interim payment at a report is the Bochner
integral of its payment slice, `0` by convention where that slice is not integrable, so `hIC` and
`hIR` constrain that value at such reports. Then the expected revenue of the mechanism is at most
four times the anonymous-pricing benchmark, the real supremum of the expected receipts of the
nonnegative common prices (a least upper bound, since that set is bounded above; it need not be
attained).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1: for independent regular values, the worst-case ratio of ex ante
relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which the authors
evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction revenue is at
most that factor times optimal anonymous-pricing revenue. Their worst cases are triangular
distributions with an atom at the top value, and they do not claim the factor is sharp for the
optimal auction against anonymous pricing. The result here is a coarser factor four. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν) '' Ici 0) :=
  integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular ν h0 hreg hpm hp hfeas hx hIC
    hIR (fun r hr => le_csSup (bddAbove_expectedAnonymousRevenue_of_isRegular ν h0 hreg)
      ⟨r, hr, rfl⟩)

/-- **Revenue at most four times any bound on anonymous-pricing receipts, with integrable
payment slices.** For finitely many independent value laws `ν i`,
probability laws on `[0, ∞)` with concave raw quantile-revenue curves on `(0, 1]`
(`IsRegular`), consider a mechanism with a measurable allocation rule `p` that is ex post
feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments `x` that are jointly
integrable under `Measure.pi ν`, interim rules that are incentive compatible for all types and
reports in `[0, ∞)`, and nonnegative interim utility at type `0`. In addition, the payment slice
`t ↦ x (update t i s) i` is integrable at every report `s ≥ 0`, so the interim payment at every
legal report is the expected payment and `hIC`, `hIR` are the Bayesian incentive and
participation constraints. If `A` bounds the expected receipt of every nonnegative common
price, the expected revenue of the mechanism is at most `4 * A`.

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1: for independent regular values, the worst-case ratio of
ex ante relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which the
authors evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction
revenue is at most that factor times optimal anonymous-pricing revenue. Their worst cases are
triangular distributions with an atom at the top value, and they do not claim the factor is
sharp for the optimal auction against anonymous pricing. The result here is a coarser factor
four. -/
theorem integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular_of_slices
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) {A : ℝ}
    (hA : ∀ r, 0 ≤ r → ∫ v, anonymousReceipt r v ∂Measure.pi ν ≤ A) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤ 4 * A :=
  integral_sum_payment_le_four_mul_of_anonymous_le_of_isRegular ν h0 hreg hpm hp hfeas hx hIC
    hIR hA

/-- **Revenue at most four times the anonymous-pricing benchmark, with integrable payment slices.**
For finitely many independent value laws `ν i`, probability laws on `[0, ∞)` with concave raw
quantile-revenue curves on `(0, 1]` (`IsRegular`), consider a mechanism with a measurable allocation
rule `p` that is ex post feasible at every profile (`p t i ∈ [0, 1]`, `∑ i, p t i ≤ 1`), payments
`x` that are jointly integrable under `Measure.pi ν`, interim rules that are incentive compatible
for all types and reports in `[0, ∞)`, and nonnegative interim utility at type `0`. In addition, the
payment slice `t ↦ x (update t i s) i` is integrable at every report `s ≥ 0`, so the interim payment
at every legal report is the expected payment and `hIC`, `hIR` are the Bayesian incentive and
participation constraints. Then the expected revenue of the mechanism is at most four times the
anonymous-pricing benchmark, the real supremum of the expected receipts of the nonnegative common
prices (a least upper bound, since that set is bounded above; it need not be attained).

Source: Alaei, Hartline, Niazadeh, Pountourakis and Yuan, “Optimal auctions vs. anonymous pricing”
(arXiv:1507.02615v1), Theorem 1.1: for independent regular values, the worst-case ratio of ex ante
relaxation revenue to optimal anonymous-pricing revenue is `1 + V(Q⁻¹(1))`, which the authors
evaluate numerically as `e ≈ 2.718`; their introduction derives that optimal auction revenue is at
most that factor times optimal anonymous-pricing revenue. Their worst cases are triangular
distributions with an atom at the top value, and they do not claim the factor is sharp for the
optimal auction against anonymous pricing. The result here is a coarser factor four. -/
theorem integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law_of_slices
    (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] (h0 : ∀ i, ν i (Iio 0) = 0)
    (hreg : ∀ i, IsRegular (ν i))
    {p x : (ι → ℝ) → ι → ℝ} (hpm : ∀ i, Measurable fun t => p t i)
    (hp : ∀ t i, p t i ∈ Icc (0 : ℝ) 1) (hfeas : ∀ t, ∑ i, p t i ≤ 1)
    (hx : ∀ i, Integrable (fun t => x t i) (Measure.pi ν))
    (_hslice : HasIntegrableReportSlices (Measure.pi ν) x (fun _ => Ici 0))
    (hIC : ∀ i b, IsIncentiveCompatibleOn (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0 b)
    (hIR : ∀ i, 0 ≤ truthfulUtility (interimAlloc (Measure.pi ν) p i)
      (interimPayment (Measure.pi ν) x i) 0) :
    ∫ t, ∑ i, x t i ∂(Measure.pi ν) ≤
      4 * sSup ((fun r => ∫ v, anonymousReceipt r v ∂Measure.pi ν) '' Ici 0) :=
  integral_sum_payment_le_four_mul_anonymousPricing_of_isRegular_law ν h0 hreg hpm hp hfeas hx
    hIC hIR

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
