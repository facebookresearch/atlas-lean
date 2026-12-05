/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.Thiele
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The prospective reserve as a conditional expected present value

Let `τ`, the remaining lifetime of a life, be a measurable real random variable on a probability
space `(Ω, P)`, and let `n` be real. A contract on `[0, n]` pays a death benefit `b(τ)` at `τ` if
`τ ≤ n`, survival payments at rate `g` and receives premiums at rate `π` while the life is alive,
and pays an endowment `E` at `n` if `τ > n`; money is discounted at the force of interest `δ`. The
rates `δ`, `μ`, `b`, `g` and `π` are real functions continuous on `[0, n]`, and `μ` is the hazard
rate of `τ` on `[0, n]` in the sense that `P(τ > s | τ > t) = exp (-∫ₜˢ μ)` for
`0 ≤ t ≤ s ≤ n`. Nothing is assumed about the law of `τ` beyond `n`. The prospective reserve
`V(t) = ∫ₜⁿ e^{-∫ₜˢ (δ + μ)} (μ(s) b(s) + g(s) - π(s)) ds + e^{-∫ₜⁿ (δ + μ)} E` is the two-state
reserve `twoStateReserve δ μ (π - g) b n E t` with premium rate `π - g`.

## Main definitions

* `twoStateFutureLoss δ b g π n E t x`: for `0 ≤ t ≤ n` and `x > t`, the present value at `t` of
  the benefits less the premiums paid from `t` on when the life dies at `x`.

## Main results

* `integral_cond_twoStateFutureLoss_eq_twoStateReserve`: for every `t ∈ [0, n]`, `P(τ > t) > 0`,
  the future loss is integrable given `τ > t`, and its conditional expectation given `τ > t` is
  `V(t)`; `V` is continuous on `[0, n]`, `V(n) = E` and `V` satisfies Thiele's equation
  `V' = δV + π - g - μ(b - V)` on `(0, n)`; and every function continuous on `[0, n]` that
  satisfies it there, with terminal value `E`, is that conditional expectation at every
  `t ∈ [0, n]`.

The proof shows that for `t ∈ [0, n]` the law of `τ` given `τ > t` has the density
`μ(s) exp (-∫ₜˢ μ)` on `(t, n]` (the continuous hazard is nonnegative there, as the survival
function decreases), integrates the survival payments by parts, takes Thiele's equation from
`thiele_differentialEquation`, and proves that its solution is unique with the mean value theorem.

## References

* D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life Contingent
  Risks*, Cambridge University Press, Chapter 7 (policy values for policies with continuous cash
  flows, and Thiele's differential equation).
-/

@[expose] public section

namespace Domains.Economics.Actuarial

open MeasureTheory ProbabilityTheory Set

/-- **Future loss of a two-state life contract.** For a force of interest `δ`, a death benefit
`b`, a survival payment rate `g`, a premium rate `π`, a term `n` and an endowment `E`, the future
loss at time `t` of a life that dies at time `x` is the sum `L_t(x)` of the discounted death benefit
`e^{-∫ₜˣ δ} b(x)` if `x ≤ n` (else `0`), the discounted survival payments less premiums
`∫ₜ^{min(x, n)} e^{-∫ₜˢ δ} (g(s) - π(s)) ds`, and the discounted endowment `e^{-∫ₜⁿ δ} E` if
`x > n` (else `0`): a death at the term, `x = n`, earns the death benefit and not the endowment.
The integrals are oriented interval integrals, and the formula is read for all real `t` and `x`;
for `0 ≤ t ≤ n` and `x > t` it is the present value at `t` of the benefits less the premiums paid
from `t` on.

Source: the policies with continuous cash flows of D. C. M. Dickson, M. R. Hardy and H. R. Waters,
*Actuarial Mathematics for Life Contingent Risks*, Cambridge University Press, Chapter 7. -/
noncomputable def twoStateFutureLoss (δ b g π : ℝ → ℝ) (n E t x : ℝ) : ℝ :=
  ((if x ≤ n then Real.exp (-∫ u in t..x, δ u) * b x else 0) +
    ∫ s in t..min x n, Real.exp (-∫ u in t..s, δ u) * (g s - π s)) +
    if n < x then Real.exp (-∫ u in t..n, δ u) * E else 0

-- A law `ν` on `ℝ` with `ν (s, ∞) = exp (-∫ u in t..s, μ u)` on `[t, n]`, for a continuous `μ`,
-- has the density `μ s * exp (-∫ u in t..s, μ u)` on `(t, n]`.
private theorem setIntegral_Ioc_of_survival {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {μ : ℝ → ℝ} (hμ : Continuous μ) (φ : ℝ → ℝ) {t n : ℝ} (htn : t ≤ n)
    (hsurv : ∀ s ∈ Icc t n, ν (Ioi s) = ENNReal.ofReal (Real.exp (-∫ u in t..s, μ u))) :
    ∫ x in Ioc t n, φ x ∂ν = ∫ s in t..n, φ s * (μ s * Real.exp (-∫ u in t..s, μ u)) := by
  rcases htn.eq_or_lt with rfl | htn'
  · simp
  set S : ℝ → ℝ := fun s => Real.exp (-∫ u in t..s, μ u) with hS
  have hM (s : ℝ) : HasDerivAt (fun s => ∫ u in t..s, μ u) (μ s) s :=
    (hμ.integral_hasStrictDerivAt t s).hasDerivAt
  have hMc : Continuous fun s => ∫ u in t..s, μ u :=
    continuous_iff_continuousAt.2 fun s => (hM s).continuousAt
  have hSc : Continuous S := Real.continuous_exp.comp hMc.neg
  have hSd (s : ℝ) : HasDerivAt (fun s => -S s) (μ s * S s) s := by
    have h := ((hM s).neg.exp).neg
    convert h using 1
    simp only [S, Pi.neg_apply]
    ring
  -- The cumulative hazard is monotone on `[t, n]`, so the continuous `μ` is nonnegative there.
  have hmono : MonotoneOn (fun s => ∫ u in t..s, μ u) (Icc t n) := by
    intro s hs s' hs' hss'
    have h1 : ν (Ioi s') ≤ ν (Ioi s) := measure_mono (Ioi_subset_Ioi hss')
    rw [hsurv s hs, hsurv s' hs', ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      Real.exp_le_exp] at h1
    linarith
  have hμnn : ∀ s ∈ Icc t n, 0 ≤ μ s := by
    have hIoo : Ioo t n ⊆ {s | 0 ≤ μ s} := by
      intro s hs
      have h := hmono.derivWithin_nonneg (x := s)
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2), (hM s).deriv] at h
    have h := closure_minimal hIoo (isClosed_le continuous_const hμ)
    rwa [closure_Ioo htn'.ne] at h
  have hdc : Continuous fun s => μ s * S s := hμ.mul hSc
  set f : ℝ → ENNReal := fun s => ENNReal.ofReal (μ s * S s) with hf
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp hdc.measurable
  -- The law restricted to `(t, n]` is the measure with density `μ S`.
  have hlaw : ν.restrict (Ioc t n) = (volume.restrict (Ioc t n)).withDensity f := by
    refine Measure.ext_of_Iic _ _ fun a => ?_
    set c := max t (min a n) with hc
    have hct : t ≤ c := le_max_left _ _
    have hcn : c ≤ n := max_le htn (min_le_right _ _)
    have hset : Iic a ∩ Ioc t n = Ioc t c := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, hc]
      constructor
      · rintro ⟨hxa, htx, hxn⟩
        exact ⟨htx, le_max_of_le_right (le_min hxa hxn)⟩
      · rintro ⟨htx, hxc⟩
        have hx : x ≤ min a n := by
          rcases le_max_iff.1 hxc with h | h
          · exact absurd h (not_le.2 htx)
          · exact h
        exact ⟨hx.trans (min_le_left _ _), htx, hx.trans (min_le_right _ _)⟩
    rw [Measure.restrict_apply measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset]
    have hS0 : S t = 1 := by simp [S]
    have hL : ν (Ioc t c) = ENNReal.ofReal (1 - S c) := by
      rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hct) measurableSet_Ioi.nullMeasurableSet
        (measure_ne_top _ _), hsurv t ⟨le_rfl, htn⟩, hsurv c ⟨hct, hcn⟩,
        ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero]
    have hint : ∫ s in t..c, μ s * S s = 1 - S c := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hSd s)
        (hdc.intervalIntegrable _ _), hS0]
      ring
    rw [hL, ← hint, intervalIntegral.integral_of_le hct, ofReal_integral_eq_lintegral_ofReal]
    · exact hdc.integrableOn_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (hμnn s ⟨hs.1.le, hs.2.trans hcn⟩) (Real.exp_pos _).le
  rw [hlaw, integral_withDensity_eq_integral_toReal_smul hfm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le htn]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  simp only [f, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (hμnn s (Ioc_subset_Icc_self hs)) (Real.exp_pos _).le)]
  ring

-- The future loss is integrable and its expectation is the reserve, for continuous rates, under a
-- law of `τ` concentrated on `(t, ∞)` with survival function `exp (-∫ u in t..s, μ u)` on `[t, n]`.
private theorem integral_twoStateFutureLoss_of_survival {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {τ : Ω → ℝ} (hτ : Measurable τ)
    {δ μ b g π : ℝ → ℝ} (hδ : Continuous δ) (hμ : Continuous μ) (hb : Continuous b)
    (hg : Continuous g) (hπ : Continuous π) {t n : ℝ} (htn : t ≤ n) (E : ℝ)
    (hpos : ∀ᵐ ω ∂Q, t < τ ω)
    (hsurv : ∀ s ∈ Icc t n, Q {ω | s < τ ω} = ENNReal.ofReal (Real.exp (-∫ u in t..s, μ u))) :
    Integrable (fun ω => twoStateFutureLoss δ b g π n E t (τ ω)) Q ∧
      ∫ ω, twoStateFutureLoss δ b g π n E t (τ ω) ∂Q = twoStateReserve δ μ (π - g) b n E t := by
  set D : ℝ → ℝ := fun s => Real.exp (-∫ u in t..s, δ u) with hD
  set S : ℝ → ℝ := fun s => Real.exp (-∫ u in t..s, μ u) with hS
  set Φ : ℝ → ℝ := fun y => ∫ s in t..y, D s * (g s - π s) with hΦ
  have hδd (s : ℝ) : HasDerivAt (fun s => ∫ u in t..s, δ u) (δ s) s :=
    (hδ.integral_hasStrictDerivAt t s).hasDerivAt
  have hμd (s : ℝ) : HasDerivAt (fun s => ∫ u in t..s, μ u) (μ s) s :=
    (hμ.integral_hasStrictDerivAt t s).hasDerivAt
  have hDc : Continuous D :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun s => (hδd s).continuousAt).neg
  have hSc : Continuous S :=
    Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun s => (hμd s).continuousAt).neg
  have hkc : Continuous fun s => D s * (g s - π s) := hDc.mul (hg.sub hπ)
  have hΦd (s : ℝ) : HasDerivAt Φ (D s * (g s - π s)) s :=
    (hkc.integral_hasStrictDerivAt t s).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦd s).continuousAt
  have hSd (s : ℝ) : HasDerivAt (fun s => -S s) (μ s * S s) s := by
    have h := ((hμd s).neg.exp).neg
    convert h using 1
    simp only [S, Pi.neg_apply]
    ring
  set φ : ℝ → ℝ := fun x => D x * b x + Φ x with hφ
  have hφc : Continuous φ := (hDc.mul hb).add hΦc
  set c : ℝ := Φ n + D n * E with hc
  -- On `τ > t` the future loss is `φ τ` on `τ ≤ n` and `c` on `τ > n`.
  have hae : (fun ω => twoStateFutureLoss δ b g π n E t (τ ω)) =ᵐ[Q]
      fun ω => (Ioc t n).indicator φ (τ ω) + {ω | n < τ ω}.indicator (fun _ => c) ω := by
    filter_upwards [hpos] with ω hω
    simp only [twoStateFutureLoss]
    by_cases hx : τ ω ≤ n
    · have hmem : τ ω ∈ Ioc t n := ⟨hω, hx⟩
      have hnot : ω ∉ {ω | n < τ ω} := fun h => absurd hx (not_le.2 h)
      rw [indicator_of_mem hmem, indicator_of_notMem hnot, ite_eq_left hx,
        ite_eq_right (not_lt.2 hx), min_eq_left hx]
    · have hx' : n < τ ω := not_le.1 hx
      have hnot : τ ω ∉ Ioc t n := fun h => hx h.2
      have hmem : ω ∈ {ω | n < τ ω} := hx'
      rw [indicator_of_notMem hnot, indicator_of_mem hmem, ite_eq_right hx, ite_eq_left hx',
        min_eq_right hx'.le]
      simp only [c, Φ, D, zero_add]
  have hA : MeasurableSet {ω | n < τ ω} := hτ measurableSet_Ioi
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφc.continuousOn (s := Icc t n))
  have hint1 : Integrable (fun ω => (Ioc t n).indicator φ (τ ω)) Q := by
    refine Integrable.of_bound
      ((hφc.measurable.indicator measurableSet_Ioc).comp hτ).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    by_cases hx : τ ω ∈ Ioc t n
    · rw [indicator_of_mem hx]
      exact hC _ (Ioc_subset_Icc_self hx)
    · rw [indicator_of_notMem hx, norm_zero]
      exact (norm_nonneg _).trans (hC t ⟨le_rfl, htn⟩)
  have hint2 : Integrable (fun ω => {ω | n < τ ω}.indicator (fun _ => c) ω) Q :=
    (integrable_const c).indicator hA
  have hνsurv : ∀ s ∈ Icc t n, (Q.map τ) (Ioi s) =
      ENNReal.ofReal (Real.exp (-∫ u in t..s, μ u)) := fun s hs => by
    rw [Measure.map_apply hτ measurableSet_Ioi]
    exact hsurv s hs
  have h1 : ∫ ω, (Ioc t n).indicator φ (τ ω) ∂Q = ∫ x in Ioc t n, φ x ∂(Q.map τ) := by
    rw [← integral_indicator measurableSet_Ioc, integral_map hτ.aemeasurable
      (hφc.measurable.indicator measurableSet_Ioc).aestronglyMeasurable]
  have h2 : ∫ ω, {ω | n < τ ω}.indicator (fun _ => c) ω ∂Q = S n * c := by
    rw [integral_indicator_const c hA, measureReal_def, hsurv n ⟨htn, le_rfl⟩,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  refine ⟨(hint1.add hint2).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hint1 hint2, h1, h2,
    setIntegral_Ioc_of_survival hμ φ htn hνsurv]
  -- Integrate the survival-payment term by parts.
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := t) (b := n) (u := Φ)
    (v := fun s => -S s) (u' := fun s => D s * (g s - π s)) (v' := fun s => μ s * S s)
    (fun x _ => hΦd x) (fun x _ => hSd x) (hkc.intervalIntegrable _ _)
    ((hμ.mul hSc).intervalIntegrable _ _)
  have hΦt : Φ t = 0 := intervalIntegral.integral_same
  have hF (s : ℝ) : Real.exp (-∫ u in t..s, δ u + μ u) = D s * S s := by
    rw [intervalIntegral.integral_add (hδ.intervalIntegrable _ _) (hμ.intervalIntegrable _ _),
      neg_add, Real.exp_add]
  have hsplit : ∫ s in t..n, φ s * (μ s * S s) =
      (∫ s in t..n, D s * b s * (μ s * S s)) + ∫ s in t..n, Φ s * (μ s * S s) := by
    rw [← intervalIntegral.integral_add (f := fun s => D s * b s * (μ s * S s))
      (g := fun s => Φ s * (μ s * S s)) (((hDc.mul hb).mul (hμ.mul hSc)).intervalIntegrable _ _)
      ((hΦc.mul (hμ.mul hSc)).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [φ]
    ring
  have hsplit' : ∫ s in t..n, D s * S s * (μ s * b s - (π - g) s) =
      (∫ s in t..n, D s * b s * (μ s * S s)) + ∫ s in t..n, D s * (g s - π s) * S s := by
    rw [← intervalIntegral.integral_add (f := fun s => D s * b s * (μ s * S s))
      (g := fun s => D s * (g s - π s) * S s)
      (((hDc.mul hb).mul (hμ.mul hSc)).intervalIntegrable _ _)
      ((hkc.mul hSc).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [Pi.sub_apply]
    ring
  have hV : twoStateReserve δ μ (π - g) b n E t =
      (∫ s in t..n, D s * S s * (μ s * b s - (π - g) s)) + D n * S n * E := by
    simp only [twoStateReserve, hF]
  have hk : ∫ s in t..n, D s * (g s - π s) * -S s = -∫ s in t..n, D s * (g s - π s) * S s := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => by ring
  beta_reduce at hparts
  rw [hV, hsplit, hsplit', hparts, hΦt, hk]
  simp only [c]
  ring

-- With continuous rates, the reserve factors through the primitive `A x = ∫ u in 0..x, δ u + μ u`.
private theorem twoStateReserve_eq_exp_primitive {δ μ π b : ℝ → ℝ} (hδ : Continuous δ)
    (hμ : Continuous μ) (T g t : ℝ) :
    twoStateReserve δ μ π b T g t =
      Real.exp (∫ u in (0 : ℝ)..t, δ u + μ u) *
        ((∫ s in t..T, Real.exp (-∫ u in (0 : ℝ)..s, δ u + μ u) * (μ s * b s - π s)) +
          Real.exp (-∫ u in (0 : ℝ)..T, δ u + μ u) * g) := by
  have hi (a c : ℝ) : IntervalIntegrable (fun u => δ u + μ u) volume a c :=
    (hδ.add hμ).intervalIntegrable a c
  have hF (s : ℝ) : Real.exp (-∫ u in t..s, δ u + μ u) =
      Real.exp (∫ u in (0 : ℝ)..t, δ u + μ u) * Real.exp (-∫ u in (0 : ℝ)..s, δ u + μ u) := by
    rw [← intervalIntegral.integral_interval_sub_left (hi 0 s) (hi 0 t), ← Real.exp_add]
    congr 1
    ring
  simp only [twoStateReserve, hF]
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  · refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  · ring

-- With continuous rates, a function continuous on `[0, n]` that solves Thiele's equation on
-- `(0, n)` with terminal value `E` is the reserve.
private theorem eqOn_twoStateReserve_of_hasDerivAt {δ μ π b W : ℝ → ℝ} (hδ : Continuous δ)
    (hμ : Continuous μ) (hπ : Continuous π) (hb : Continuous b) {n E : ℝ}
    (hW : ContinuousOn W (Icc 0 n))
    (hderiv : ∀ t ∈ Ioo 0 n, HasDerivAt W ((δ t + μ t) * W t + π t - μ t * b t) t)
    (hWn : W n = E) : EqOn W (twoStateReserve δ μ π b n E) (Icc 0 n) := by
  set A : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, δ u + μ u with hA
  set q : ℝ → ℝ := fun s => Real.exp (-A s) * (μ s * b s - π s) with hq
  have hAd (x : ℝ) : HasDerivAt A (δ x + μ x) x :=
    ((hδ.add hμ).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun x => (hAd x).continuousAt
  have hqc : Continuous q := (Real.continuous_exp.comp hAc.neg).mul ((hμ.mul hb).sub hπ)
  have hQd (x : ℝ) : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, q s) (q x) x :=
    (hqc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hQc : Continuous fun x => ∫ s in (0 : ℝ)..x, q s :=
    continuous_iff_continuousAt.2 fun x => (hQd x).continuousAt
  set h : ℝ → ℝ := fun x => W x * Real.exp (-A x) + ∫ s in (0 : ℝ)..x, q s with hh
  have hhd (x : ℝ) (hx : x ∈ Ioo 0 n) : HasDerivAt h 0 x := by
    have h' := ((hderiv x hx).mul (hAd x).neg.exp).add (hQd x)
    convert h' using 1
    simp only [q, Pi.neg_apply]
    ring
  have hhc : ContinuousOn h (Icc 0 n) :=
    (hW.mul (Real.continuous_exp.comp hAc.neg).continuousOn).add hQc.continuousOn
  intro t ht
  have hconst : h t = h n := by
    rcases ht.2.eq_or_lt with rfl | htn
    · rfl
    obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) htn
      (hhc.mono (Icc_subset_Icc_left ht.1)) fun x hx => hhd x ⟨ht.1.trans_lt hx.1, hx.2⟩
    have hne : n - t ≠ 0 := sub_ne_zero.2 htn.ne'
    rw [eq_div_iff hne, zero_mul] at hc'
    linarith
  simp only [hh, hWn] at hconst
  have hsub := intervalIntegral.integral_interval_sub_left
    (hqc.intervalIntegrable (μ := volume) 0 n) (hqc.intervalIntegrable 0 t)
  have hexp : Real.exp (A t) * Real.exp (-A t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [twoStateReserve_eq_exp_primitive hδ hμ]
  change W t = Real.exp (A t) * ((∫ s in t..n, q s) + Real.exp (-A n) * E)
  calc W t = Real.exp (A t) * Real.exp (-A t) * W t := by rw [hexp, one_mul]
    _ = Real.exp (A t) * ((∫ s in t..n, q s) + Real.exp (-A n) * E) := by
      rw [mul_assoc]
      congr 1
      linarith

-- The reserve depends only on the rates on a set containing `[t, T]`.
private theorem twoStateReserve_congr {δ μ π b δ' μ' π' b' : ℝ → ℝ} {s : Set ℝ} {T g t : ℝ}
    (hs : uIcc t T ⊆ s) (hδ : EqOn δ δ' s) (hμ : EqOn μ μ' s) (hπ : EqOn π π' s)
    (hb : EqOn b b' s) : twoStateReserve δ μ π b T g t = twoStateReserve δ' μ' π' b' T g t := by
  have hF (x : ℝ) (hx : x ∈ uIcc t T) :
      Real.exp (-∫ u in t..x, δ u + μ u) = Real.exp (-∫ u in t..x, δ' u + μ' u) := by
    congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := hs (uIcc_subset_uIcc left_mem_uIcc hx hu)
    simp only [hδ hu', hμ hu']
  simp only [twoStateReserve]
  congr 1
  · refine intervalIntegral.integral_congr fun x hx => ?_
    simp only [hF x hx, hμ (hs hx), hb (hs hx), hπ (hs hx)]
  · rw [hF T right_mem_uIcc]

-- The future loss at `t ∈ [0, n]` of a death at `x ≥ t` depends only on the rates on `[0, n]`.
private theorem twoStateFutureLoss_congr {δ b g π δ' b' g' π' : ℝ → ℝ} {n E t x : ℝ}
    (ht : 0 ≤ t) (htx : t ≤ x) (htn : t ≤ n) (hδ : EqOn δ δ' (Icc 0 n))
    (hb : EqOn b b' (Icc 0 n)) (hg : EqOn g g' (Icc 0 n)) (hπ : EqOn π π' (Icc 0 n)) :
    twoStateFutureLoss δ b g π n E t x = twoStateFutureLoss δ' b' g' π' n E t x := by
  have hD (y : ℝ) (hty : t ≤ y) (hyn : y ≤ n) : ∫ u in t..y, δ u = ∫ u in t..y, δ' u := by
    refine intervalIntegral.integral_congr fun u hu => hδ ?_
    rw [uIcc_of_le hty] at hu
    exact ⟨ht.trans hu.1, hu.2.trans hyn⟩
  have h1 : (if x ≤ n then Real.exp (-∫ u in t..x, δ u) * b x else 0) =
      if x ≤ n then Real.exp (-∫ u in t..x, δ' u) * b' x else 0 := by
    split_ifs with hxn
    · rw [hD x htx hxn, hb ⟨ht.trans htx, hxn⟩]
    · rfl
  have h2 : ∫ s in t..min x n, Real.exp (-∫ u in t..s, δ u) * (g s - π s) =
      ∫ s in t..min x n, Real.exp (-∫ u in t..s, δ' u) * (g' s - π' s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (le_min htx htn)] at hs
    have hsn : s ≤ n := hs.2.trans (min_le_right _ _)
    simp only [hD s hs.1 hsn, hg ⟨ht.trans hs.1, hsn⟩, hπ ⟨ht.trans hs.1, hsn⟩]
  simp only [twoStateFutureLoss, h1, h2, hD n htn le_rfl]

/-- **The prospective reserve is the conditional expected present value of future cash flows.**
Let `τ`, the remaining lifetime of a life, be a measurable real random variable on a probability
space `(Ω, P)`, let `n` be real and let `δ`, `μ`, `b`, `g` and `π` be real functions continuous on
`[0, n]`. Suppose that `μ` is the hazard rate of `τ` on `[0, n]`:
`P(τ > s | τ > t) = exp (-∫ₜˢ μ)` for `0 ≤ t ≤ s ≤ n`, where `P(A | B) = P(A ∩ B) / P(B)`, which
is `0` when `P(B) = 0` (`ProbabilityTheory.cond`). Nothing is assumed about the law of `τ` beyond
`n`. A contract pays the death benefit `b(τ)` at `τ` if `τ ≤ n`, survival payments at rate `g` and
receives premiums at rate `π` while the life is alive, and pays the endowment `E` at `n` if `τ > n`;
at time `t` its future loss `L_t(τ)` (`twoStateFutureLoss`) is the sum of
`e^{-∫ₜ^τ δ} b(τ) 1{τ ≤ n}`, `∫ₜ^{min(τ, n)} e^{-∫ₜˢ δ} (g(s) - π(s)) ds` and
`e^{-∫ₜⁿ δ} E 1{τ > n}`, the integrals being oriented interval integrals. For `0 ≤ t ≤ n` and
`τ > t`, the case the conditioning below uses, this is the present value at `t` of the cash flows
from `t` on; for `τ < t` the survival-payment integral runs backwards. Put
`V(t) = ∫ₜⁿ e^{-∫ₜˢ (δ + μ)} (μ(s) b(s) + g(s) - π(s)) ds + e^{-∫ₜⁿ (δ + μ)} E`, the two-state
reserve with premium rate `π - g` (`twoStateReserve δ μ (π - g) b n E`). Then:

* for every `t ∈ [0, n]`, `P(τ > t) > 0`, `L_t(τ)` is integrable against `P` conditioned on
  `τ > t`, and the conditional expected present value of the future loss given `τ > t`,
  `𝔼[L_t(τ) | τ > t] = 𝔼[L_t(τ); τ > t] / P(τ > t)`, the integral of `L_t(τ)` against `P`
  conditioned on `τ > t`, is `V(t)`;
* `V` is continuous on `[0, n]`, `V(n) = E`, and at every `t ∈ (0, n)` it satisfies Thiele's
  differential equation `V'(t) = δ(t) V(t) + π(t) - g(t) - μ(t) (b(t) - V(t))`;
* every function `W` continuous on `[0, n]` that satisfies Thiele's equation at every
  `t ∈ (0, n)`, with `W(n) = E`, is `𝔼[L_t(τ) | τ > t]` at every `t ∈ [0, n]`.

So on the contract interval `[0, n]`, the solution of Thiele's equation with terminal value `E`
exists, is unique among functions continuous on `[0, n]`, and is the conditional expected present
value of the future loss.

Source: D. C. M. Dickson, M. R. Hardy and H. R. Waters, *Actuarial Mathematics for Life Contingent
Risks*, Cambridge University Press, Chapter 7 (policy values for policies with continuous cash
flows, and Thiele's differential equation). -/
theorem integral_cond_twoStateFutureLoss_eq_twoStateReserve {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} (hτ : Measurable τ)
    {δ μ b g π : ℝ → ℝ} {n : ℝ} (E : ℝ) (hδ : ContinuousOn δ (Icc 0 n))
    (hμ : ContinuousOn μ (Icc 0 n)) (hb : ContinuousOn b (Icc 0 n))
    (hg : ContinuousOn g (Icc 0 n)) (hπ : ContinuousOn π (Icc 0 n))
    (hsurv : ∀ t ∈ Icc 0 n, ∀ s ∈ Icc t n,
      P[{ω | s < τ ω} | {ω | t < τ ω}] = ENNReal.ofReal (Real.exp (-∫ u in t..s, μ u))) :
    (∀ t ∈ Icc 0 n, 0 < P {ω | t < τ ω} ∧
      Integrable (fun ω => twoStateFutureLoss δ b g π n E t (τ ω)) P[|{ω | t < τ ω}] ∧
      ∫ ω, twoStateFutureLoss δ b g π n E t (τ ω) ∂P[|{ω | t < τ ω}] =
        twoStateReserve δ μ (π - g) b n E t) ∧
    twoStateReserve δ μ (π - g) b n E n = E ∧
    ContinuousOn (twoStateReserve δ μ (π - g) b n E) (Icc 0 n) ∧
    (∀ t ∈ Ioo 0 n, HasDerivAt (twoStateReserve δ μ (π - g) b n E)
      (δ t * twoStateReserve δ μ (π - g) b n E t + π t - g t -
        μ t * (b t - twoStateReserve δ μ (π - g) b n E t)) t) ∧
    ∀ W : ℝ → ℝ, ContinuousOn W (Icc 0 n) →
      (∀ t ∈ Ioo 0 n, HasDerivAt W (δ t * W t + π t - g t - μ t * (b t - W t)) t) → W n = E →
      ∀ t ∈ Icc 0 n, W t = ∫ ω, twoStateFutureLoss δ b g π n E t (τ ω) ∂P[|{ω | t < τ ω}] := by
  have hVn : twoStateReserve δ μ (π - g) b n E n = E := by simp [twoStateReserve]
  rcases lt_or_ge n 0 with hn | hn
  · have hI : Icc (0 : ℝ) n = ∅ := Icc_eq_empty (not_le.2 hn)
    have hO : Ioo (0 : ℝ) n = ∅ := Ioo_eq_empty (not_lt.2 hn.le)
    simp only [hI, hO, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, continuousOn_empty,
      true_and, and_true]
    exact hVn
  -- Extend each rate continuously from `[0, n]` to `ℝ` by clamping its argument.
  set cl : ℝ → ℝ := fun x => max 0 (min x n) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm (x : ℝ) : cl x ∈ Icc 0 n := ⟨le_max_left _ _, max_le hn (min_le_right _ _)⟩
  have hcli (x : ℝ) (hx : x ∈ Icc 0 n) : cl x = x := by
    simp only [hcl, min_eq_left hx.2, max_eq_right hx.1]
  have hext {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 n)) :
      Continuous (f ∘ cl) ∧ EqOn f (f ∘ cl) (Icc 0 n) :=
    ⟨hf.comp_continuous hclc hclm, fun x hx => by simp only [Function.comp_apply, hcli x hx]⟩
  obtain ⟨hδc, eδ⟩ := hext hδ
  obtain ⟨hμc, eμ⟩ := hext hμ
  obtain ⟨hbc, eb⟩ := hext hb
  obtain ⟨hgc, eg⟩ := hext hg
  obtain ⟨hπc, eπ⟩ := hext hπ
  have eπg : EqOn (π - g) (π ∘ cl - g ∘ cl) (Icc 0 n) := fun x hx => by
    simp only [Pi.sub_apply, eπ hx, eg hx]
  have hV (t : ℝ) (ht : t ∈ Icc 0 n) : twoStateReserve δ μ (π - g) b n E t =
      twoStateReserve (δ ∘ cl) (μ ∘ cl) (π ∘ cl - g ∘ cl) (b ∘ cl) n E t := by
    refine twoStateReserve_congr ?_ eδ eμ eπg eb
    rw [uIcc_of_le ht.2]
    exact Icc_subset_Icc_left ht.1
  -- The conditional expectation of the future loss.
  have hEPV (t : ℝ) (ht : t ∈ Icc 0 n) : 0 < P {ω | t < τ ω} ∧
      Integrable (fun ω => twoStateFutureLoss δ b g π n E t (τ ω)) P[|{ω | t < τ ω}] ∧
      ∫ ω, twoStateFutureLoss δ b g π n E t (τ ω) ∂P[|{ω | t < τ ω}] =
        twoStateReserve δ μ (π - g) b n E t := by
    have hA : MeasurableSet {ω | t < τ ω} := hτ measurableSet_Ioi
    have hself := hsurv t ht t ⟨le_rfl, ht.2⟩
    simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
      at hself
    have hP : P {ω | t < τ ω} ≠ 0 := by
      intro h0
      rw [cond_eq_zero_of_meas_eq_zero h0] at hself
      simp at hself
    have := cond_isProbabilityMeasure (μ := P) hP
    refine ⟨pos_iff_ne_zero.2 hP, ?_⟩
    have hpos : ∀ᵐ ω ∂P[|{ω | t < τ ω}], t < τ ω := ae_cond_mem hA
    have hsurv' : ∀ s ∈ Icc t n, P[|{ω | t < τ ω}] {ω | s < τ ω} =
        ENNReal.ofReal (Real.exp (-∫ u in t..s, (μ ∘ cl) u)) := by
      intro s hs
      rw [hsurv t ht s hs]
      congr 3
      refine intervalIntegral.integral_congr fun u hu => eμ ?_
      rw [uIcc_of_le hs.1] at hu
      exact ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
    have hae : (fun ω => twoStateFutureLoss δ b g π n E t (τ ω)) =ᵐ[P[|{ω | t < τ ω}]]
        fun ω => twoStateFutureLoss (δ ∘ cl) (b ∘ cl) (g ∘ cl) (π ∘ cl) n E t (τ ω) :=
      hpos.mono fun ω hω => twoStateFutureLoss_congr ht.1 hω.le ht.2 eδ eb eg eπ
    obtain ⟨hint, heq⟩ :=
      integral_twoStateFutureLoss_of_survival hτ hδc hμc hbc hgc hπc ht.2 E hpos hsurv'
    exact ⟨hint.congr hae.symm, by rw [integral_congr_ae hae, heq, hV t ht]⟩
  refine ⟨hEPV, hVn, ?_, ?_, ?_⟩
  · -- Continuity: the reserve of the clamped rates is continuous.
    refine ContinuousOn.congr (f := twoStateReserve (δ ∘ cl) (μ ∘ cl) (π ∘ cl - g ∘ cl) (b ∘ cl)
      n E) ?_ fun t ht => hV t ht
    have hr : Continuous fun u => (δ ∘ cl) u + (μ ∘ cl) u := hδc.add hμc
    have hAd (x : ℝ) : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, (δ ∘ cl) u + (μ ∘ cl) u)
        ((δ ∘ cl) x + (μ ∘ cl) x) x := (hr.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hAc : Continuous fun x => ∫ u in (0 : ℝ)..x, (δ ∘ cl) u + (μ ∘ cl) u :=
      continuous_iff_continuousAt.2 fun x => (hAd x).continuousAt
    have hqc : Continuous fun s => Real.exp (-∫ u in (0 : ℝ)..s, (δ ∘ cl) u + (μ ∘ cl) u) *
        ((μ ∘ cl) s * (b ∘ cl) s - (π ∘ cl - g ∘ cl) s) :=
      (Real.continuous_exp.comp hAc.neg).mul ((hμc.mul hbc).sub (hπc.sub hgc))
    have hIc : Continuous fun x => ∫ s in x..n, Real.exp (-∫ u in (0 : ℝ)..s,
        (δ ∘ cl) u + (μ ∘ cl) u) * ((μ ∘ cl) s * (b ∘ cl) s - (π ∘ cl - g ∘ cl) s) := by
      have h := intervalIntegral.continuous_primitive (μ := volume)
        (fun a c => hqc.intervalIntegrable a c) n
      convert h.neg using 1
      funext x
      rw [intervalIntegral.integral_symm, Pi.neg_apply]
    have hc := (Real.continuous_exp.comp hAc).mul (hIc.add (continuous_const
      (y := Real.exp (-∫ u in (0 : ℝ)..n, (δ ∘ cl) u + (μ ∘ cl) u) * E)))
    refine (hc.congr fun x => ?_).continuousOn
    exact (twoStateReserve_eq_exp_primitive hδc hμc n E x).symm
  · -- Thiele's equation, from the existing two-state result with premium rate `π - g`.
    intro t ht
    have hn' : 0 < n := ht.1.trans ht.2
    refine ((thiele_differentialEquation E hn' hδ hμ (hπ.sub hg) hb).2 t ht).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  · -- Uniqueness: every solution is the reserve, hence the conditional expectation.
    intro W hW hderiv hWn t ht
    have hderiv' (x : ℝ) (hx : x ∈ Ioo 0 n) : HasDerivAt W
        (((δ ∘ cl) x + (μ ∘ cl) x) * W x + (π ∘ cl - g ∘ cl) x - (μ ∘ cl) x * (b ∘ cl) x) x := by
      have hx' := Ioo_subset_Icc_self hx
      refine (hderiv x hx).congr_deriv ?_
      simp only [Pi.sub_apply, ← eδ hx', ← eμ hx', ← eπ hx', ← eg hx', ← eb hx']
      ring
    rw [eqOn_twoStateReserve_of_hasDerivAt hδc hμc (hπc.sub hgc) hbc hW hderiv' hWn ht,
      ← hV t ht, (hEPV t ht).2.2]

end Domains.Economics.Actuarial
