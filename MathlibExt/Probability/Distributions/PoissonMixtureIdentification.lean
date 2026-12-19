/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Identifying a mixed Poisson rate from count tails

Above any fixed count cutoff the unnormalized masses determine the entire mixing measure
away from rate zero. Normalizing those count masses loses exactly one additional scale.
-/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped NNReal ENNReal Topology ProbabilityTheory
namespace ProbabilityTheory.PoissonMixture

private abbrev castR := ((↑) : ℝ≥0 → ℝ)
private abbrev mix (μ : Measure ℝ≥0) := μ.bind poissonMeasure
private instance finite_mix (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.bind poissonMeasure) := by
  change IsFiniteMeasure (μ.bind poissonMeasureKernel); infer_instance

private abbrev halfPlane := {z : ℂ | z.re < 0}
private def weight (j : ℕ) (r : ℝ≥0) := (r : ℝ) ^ j * Real.exp (-(r : ℝ))
private def damp (μ : Measure ℝ≥0) (j : ℕ) := μ.withDensity (fun r ↦ ENNReal.ofReal (weight j r))
private lemma weight_pos {r : ℝ≥0} (hr : 0 < r) (j : ℕ) : 0 < weight j r := by
  exact mul_pos (pow_pos (by exact_mod_cast hr) _) (Real.exp_pos _)
private lemma weight_nn (r : ℝ≥0) (j : ℕ) : 0 ≤ weight j r :=
  mul_nonneg (pow_nonneg r.2 _) (Real.exp_pos _).le
private lemma mw (j : ℕ) : Measurable (weight j) := by unfold weight; fun_prop

private lemma md (j : ℕ) : Measurable (fun r ↦ ENNReal.ofReal (weight j r)) :=
  ENNReal.measurable_ofReal.comp (mw j)

private lemma dom (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ} (ht : t < 0) :
    t ∈ interior (integrableExpSet castR μ) := by
  apply mem_interior_iff_mem_nhds.2 (mem_of_superset (Iio_mem_nhds ht) ?_)
  intro u hu; apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  apply ae_of_all; intro r; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu) r.2)

private lemma integ (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (j : ℕ) : Integrable (weight j) μ := by
  unfold weight
  simpa only [castR, neg_one_mul] using
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet (dom μ (by norm_num : (-1 : ℝ) < 0)) j
private instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (j : ℕ) : IsFiniteMeasure (damp μ j) :=
  isFiniteMeasure_withDensity_ofReal (integ μ j).hasFiniteIntegral

private lemma atom (μ : Measure ℝ≥0) (j : ℕ) :
    (mix μ).real {j} = (∫ r, weight j r ∂μ) / j.factorial := by
  rw [measureReal_def,
    Measure.bind_apply (measurableSet_singleton _) measurable_poissonMeasure.aemeasurable]
  have meas : Measurable (fun r : ℝ≥0 ↦ poissonMeasure r {j}) :=
    poissonMeasureKernel.measurable_coe (measurableSet_singleton j)
  rw [← integral_toReal (μ := μ) meas.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _),
    ← integral_div]
  apply integral_congr_ae; apply ae_of_all; intro r
  change (poissonMeasure r).real {j} = (r : ℝ) ^ j * Real.exp (-r) / j.factorial
  rw [poissonMeasure_real_singleton]; ring

private abbrev F (μ : Measure ℝ≥0) := complexMGF castR μ
private lemma analyt (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (j : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv j (F μ)) halfPlane := by
  induction j with
  | zero => exact fun _ hz ↦ analyticAt_complexMGF (dom μ hz)
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma coeff (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (j : ℕ) :
    iteratedDeriv j (F μ) (-1) = ((∫ r, weight j r ∂μ : ℝ) : ℂ) := by
  rw [iteratedDeriv_complexMGF (dom μ (by norm_num : (-1 : ℂ).re < 0))]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := weight j))
  congr with r; simp [weight, Complex.ofReal_exp]

private lemma continuation (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : ℕ)
    (h : ∀ j, (mix μ).real {j + k} = (mix ν).real {j + k}) :
    EqOn (iteratedDeriv k (F μ)) (iteratedDeriv k (F ν)) halfPlane := by
  have m (j : ℕ) : iteratedDeriv (j + k) (F μ) (-1) = iteratedDeriv (j + k) (F ν) (-1) := by
    rw [coeff, coeff]; congr 1; have H := h j; rw [atom, atom] at H
    exact (div_left_inj₀ (by positivity)).1 H
  have c : (-1 : ℂ) ∈ halfPlane := by norm_num [halfPlane]
  obtain ⟨b, hb, B⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage Complex.continuous_re) (-1 : ℂ) c
  have diff (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] := ((analyt ρ k).differentiableOn).mono B
  apply (analyt μ k).eqOn_of_preconnected_of_eventuallyEq (analyt ν k)
    ((convex_Iio (𝕜 := ℝ) 0).linear_preimage reLm).isPreconnected c
  filter_upwards [Metric.ball_mem_nhds (-1 : ℂ) hb] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz (diff μ),
    ← Complex.taylorSeries_eq_on_ball' hz (diff ν)]
  apply tsum_congr; intro j
  have E : ∀ f : ℂ → ℂ, iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j + k) f := by
    intro f; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [E, E, m]

private lemma recover (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : ℕ)
    (h : ∀ j, (mix μ).real {j + k} = (mix ν).real {j + k}) : damp μ k = damp ν k := by
  apply NNReal.isClosedEmbedding_coe.measurableEmbedding.map_injective
  apply Measure.ext_of_charFun; funext t
  have cf (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] :
      charFun ((damp ρ k).map castR) t = iteratedDeriv k (F ρ) (-1 + t * I) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), damp,
      integral_withDensity_eq_integral_toReal_smul (md k)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _,
      iteratedDeriv_complexMGF (dom ρ (by simp : (-1 + (t : ℂ) * I).re < 0))]
    congr with r; rw [ENNReal.toReal_ofReal (weight_nn r k), Complex.real_smul, weight]
    push_cast; simp only [castR]; rw [add_mul, Complex.exp_add]; ring_nf
  rw [cf, cf]; apply continuation μ ν k h; simp [halfPlane]

private def live (k : ℕ) : Set ℝ≥0 := {r | r ≠ 0 ∨ k = 0}
private lemma live_ms (k : ℕ) : MeasurableSet (live k) := by
  by_cases h : k = 0
  · simp [live, h]
  · have e : live k = ({0} : Set ℝ≥0)ᶜ := by ext; simp [live, h]
    rw [e]; exact (measurableSet_singleton _).compl
private lemma undo (μ : Measure ℝ≥0) (k : ℕ) :
    (damp μ k).withDensity (fun r ↦ (ENNReal.ofReal (weight k r))⁻¹) = μ.restrict (live k) := by
  have mi : Measurable (fun r ↦ (ENNReal.ofReal (weight k r))⁻¹) := (md k).inv
  rw [damp, ← withDensity_mul _ (md k) mi,
    ← withDensity_indicator_one (μ := μ) (live_ms k)]
  congr 1; funext r
  by_cases h : r ∈ live k
  · rw [indicator_of_mem h, Pi.one_apply, Pi.mul_apply]
    apply ENNReal.mul_inv_cancel _ ENNReal.ofReal_ne_top
    apply ne_of_gt; apply ENNReal.ofReal_pos.2; rcases h with hr | rfl
    · exact weight_pos (pos_iff_ne_zero.2 hr) k
    · simp [weight, Real.exp_pos]
  · have hr : r = 0 ∧ k ≠ 0 := by simpa [live] using h
    simp [live, weight, hr.1, hr.2]

private lemma tail_eq (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : ℕ) :
    (mix μ).restrict (Ici k) = (mix ν).restrict (Ici k) ↔
      μ.restrict (live k) = ν.restrict (live k) := by
  have value (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] (j : ℕ) (hj : k ≤ j) :
      (mix ρ).real {j} = (mix (ρ.restrict (live k))).real {j} := by
    rw [atom, atom]; congr 1; symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero; apply ae_of_all; intro x hx
    have hn : x = 0 ∧ k ≠ 0 := by simpa [live] using hx
    simp [weight, hn.1, show j ≠ 0 by omega]
  have atail (ρ : Measure ℕ) (j : ℕ) (hj : k ≤ j) : (ρ.restrict (Ici k)) {j} = ρ {j} :=
    ρ.restrict_eq_self (singleton_subset_iff.2 hj)
  constructor
  · intro h; have e := recover μ ν k (fun j ↦ by
      have he := congrArg (fun ρ : Measure ℕ ↦ ρ {j + k}) h
      simpa only [measureReal_def, atail _ _ (by omega : k ≤ j + k)] using
        congrArg ENNReal.toReal he)
    rw [← undo μ k, ← undo ν k, e]
  · intro e; apply Measure.ext_of_singleton; intro j; by_cases hj : k ≤ j
    · rw [atail _ _ hj, atail _ _ hj]
      apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1
      rw [value μ j hj, value ν j hj, e]
    · simp [Measure.restrict_apply, singleton_inter_of_notMem (show j ∉ Ici k from hj)]

/-- **Identifiability of the mixed Poisson rate.** Mixing the Poisson kernel against a finite
measure on $[0,\infty)$ identifies that measure: equality of count laws is equivalent to equality
of mixing measures. Neither bounded support nor a moment condition on the rates is required.

Sources:
- W. Feller, [*On a General Class of “Contagious” Distributions*, §2, (2.2), pp. 391–392](https://archive.org/details/sim_annals-of-mathematical-statistics_1943-12_14_4/page/392/mode/1up), for uniqueness of the probability mixing law.
- H. Teicher, [*Identifiability of Mixtures*, §3, theorem and following remark, p. 245](https://archive.org/details/sim_annals-of-mathematical-statistics_1961-03_32_1/page/245/mode/1up), for one-parameter additively closed families, including parameter zero. The statement here allows unnormalized finite measures. -/
public theorem bind_poisson_eq_iff (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    μ.bind poissonMeasure = ν.bind poissonMeasure ↔ μ = ν := by
  simpa [live] using tail_eq μ ν 0

/-- **Identification from unnormalized upper count probabilities.** For any fixed positive
threshold $k$, two finite mixing measures give the same count masses at all $j\ge k$ exactly
when their restrictions to strictly positive rates agree. The atom at rate zero is invisible.

Source: J. Valero, M. Pérez-Casany and J. Ginebra, [*On Left-Truncating and Mixing Poisson
Distributions*, §3.2, Theorem 2, (10)–(14), pp. 7–8 of the preprint](https://ddd.uab.cat/pub/prepub/2010/hdl_2072_115257/Pr966.pdf#page=7), recover
missing count probabilities from the conditional tail and the mixing mass at zero under a
finite-moment hypothesis. Here the observed tail is unnormalized and no moments are assumed. -/
public theorem restrict_bind_poisson_eq_iff (μ ν : Measure ℝ≥0)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k : ℕ} (hk : 0 < k) :
    (μ.bind poissonMeasure).restrict (Ici k) = (ν.bind poissonMeasure).restrict (Ici k) ↔
      μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
  have e : live k = Ioi 0 := by ext; simp [live, hk.ne', pos_iff_ne_zero]
  simpa only [e] using tail_eq μ ν k

/-- **The raw tail determines a probability mixing law.** If the mixing measures each have
total mass one, equality of the unnormalized count laws at and above any fixed positive
cutoff forces equality of the entire rate distributions, including their atoms at zero.

Source: J. Valero, M. Pérez-Casany and J. Ginebra, [*On Left-Truncating and Mixing Poisson
Distributions*, §3.2, Theorem 2, (10)–(14), pp. 7–8 of the preprint](https://ddd.uab.cat/pub/prepub/2010/hdl_2072_115257/Pr966.pdf#page=7), recover
missing count probabilities from the conditional tail and the mixing mass at zero under a
finite-moment hypothesis. Here the observed tail is unnormalized and no moments are assumed. -/
public theorem eq_of_restrict_bind_poisson_eq (μ ν : Measure ℝ≥0) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {k : ℕ} (hk : 0 < k)
    (h : (μ.bind poissonMeasure).restrict (Ici k) = (ν.bind poissonMeasure).restrict (Ici k)) :
    μ = ν := by
  have e := (restrict_bind_poisson_eq_iff μ ν hk).1 h
  have m := congrArg (fun ρ : Measure ℝ≥0 ↦ ρ univ) e
  simp only [Measure.restrict_apply_univ] at m
  have s : (Ioi (0 : ℝ≥0))ᶜ = {0} := by ext; simp [nonpos_iff_eq_zero]
  have zero : μ {0} = ν {0} := by
    rw [← s, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, m]
  rw [← Measure.restrict_add_restrict_compl (μ := μ) measurableSet_Ioi,
    ← Measure.restrict_add_restrict_compl (μ := ν) measurableSet_Ioi, e, s,
    Measure.restrict_singleton, Measure.restrict_singleton, zero]

private lemma cond_eq_iff_scale {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {S : Set α} (hm : μ S ≠ 0) (hn : ν S ≠ 0) :
    cond μ S = cond ν S ↔ ∃ c : ℝ≥0, 0 < c ∧ μ.restrict S = c • ν.restrict S := by
  change (μ S)⁻¹ • μ.restrict S = (ν S)⁻¹ • ν.restrict S ↔ _
  constructor
  · intro h; let c := μ S * (ν S)⁻¹
    have fin : c ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (by simpa using hn)
    have pos : 0 < c.toNNReal := ENNReal.toNNReal_pos (mul_ne_zero hm (by simp)) fin
    refine ⟨c.toNNReal, pos, ?_⟩
    change μ.restrict S = (c.toNNReal : ℝ≥0∞) • ν.restrict S; rw [ENNReal.coe_toNNReal fin]
    calc μ.restrict S = μ S • ((μ S)⁻¹ • μ.restrict S) := by
           rw [smul_smul, ENNReal.mul_inv_cancel hm (measure_ne_top _ _), one_smul]
         _ = _ := by rw [h, smul_smul]
  · rintro ⟨c, hc, e⟩; have m := congrArg (fun ρ : Measure α ↦ ρ univ) e
    simp only [Measure.restrict_apply_univ, _root_.smul_apply, smul_eq_mul, ENNReal.smul_def] at m
    change μ S = (c : ℝ≥0∞) * ν S at m
    rw [m, e]; change ((c : ℝ≥0∞) * ν S)⁻¹ • ((c : ℝ≥0∞) • ν.restrict S) = _
    rw [smul_smul, ENNReal.mul_inv (Or.inl (by exact_mod_cast hc.ne')) (Or.inl ENNReal.coe_ne_top),
      mul_right_comm, ENNReal.inv_mul_cancel (by exact_mod_cast hc.ne') ENNReal.coe_ne_top, one_mul]

/-- **What a truncated Poisson mixture identifies.** Condition the observed count law on
counts at least $k>0$. Two mixtures give the same conditional law exactly when they give the
same conditional distribution of the rate given that the rate is positive. In particular,
no relative weights among positive rates are lost, whereas their common scale is lost.
The conditioning events are required to have positive mass.

Sources:
- J. Valero, M. Pérez-Casany and J. Ginebra, [*On Left-Truncating and Mixing Poisson Distributions*, §3.2, Theorem 2, pp. 7–8 of the preprint](https://ddd.uab.cat/pub/prepub/2010/hdl_2072_115257/Pr966.pdf#page=7), describe recovery up to the mixing mass at zero under moment assumptions; their cutoff excludes its endpoint.
- C. X. Mao and B. G. Lindsay, [*Estimating the Number of Classes*, (2.1) and Lemma 2.1, PDF pp. 2–3](https://arxiv.org/pdf/0708.2153v1#page=3), identify the detection-weighted mixing law for zero truncation. Here the result compares the original positive-rate laws at any positive threshold without moment assumptions. -/
public theorem cond_bind_poisson_eq_iff (μ ν : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {k : ℕ} (hk : 0 < k) (hm : (μ.bind poissonMeasure) (Ici k) ≠ 0)
    (hn : (ν.bind poissonMeasure) (Ici k) ≠ 0) :
    cond (μ.bind poissonMeasure) (Ici k) = cond (ν.bind poissonMeasure) (Ici k) ↔
      cond μ (Ioi 0) = cond ν (Ioi 0) := by
  have zero (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] : mix ρ (Ici k) = 0 ↔ ρ (Ioi 0) = 0 := by
    have e := restrict_bind_poisson_eq_iff ρ 0 hk
    simpa only [Measure.bind_zero_left, Measure.restrict_zero, Measure.restrict_eq_zero] using e
  rw [cond_eq_iff_scale _ _ hm hn, cond_eq_iff_scale _ _ (fun e ↦ hm ((zero μ).2 e))
    (fun e ↦ hn ((zero ν).2 e))]; apply exists_congr; intro c; apply and_congr_right; intro _
  have eq := restrict_bind_poisson_eq_iff μ (c • ν) hk
  simpa only [Measure.bind_smul _ _ measurable_poissonMeasure.aemeasurable,
    Measure.restrict_smul] using eq

private abbrev obs (A : Type*) [MeasurableSpace A] : Kernel (A × ℝ≥0) (A × ℕ) :=
  (Kernel.id : Kernel A A).parallelComp poissonMeasureKernel
private abbrev slice {A : Type*} [MeasurableSpace A] (ρ : Measure (A × ℝ≥0)) (B : Set A) :=
  (ρ.restrict (Prod.fst ⁻¹' B)).map Prod.snd

private lemma slice_apply {A : Type*} [MeasurableSpace A] (ρ : Measure (A × ℝ≥0)) (B : Set A)
    {T : Set ℝ≥0} (ht : MeasurableSet T) : slice ρ B T = ρ (B ×ˢ T) := by
  rw [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht)]
  congr 1; ext; exact and_comm

private lemma rect {A : Type*} [MeasurableSpace A] (ρ : Measure (A × ℝ≥0)) {B : Set A}
    (hb : MeasurableSet B) (T : Set ℕ) : ρ.bind (obs A) (B ×ˢ T) = mix (slice ρ B) T := by
  classical
  have ht := T.to_countable.measurableSet
  have mT : Measurable (fun r ↦ poissonMeasure r T) := poissonMeasureKernel.measurable_coe ht
  rw [Measure.bind_apply (hb.prod ht) (obs A).measurable.aemeasurable, Measure.bind_apply ht
    measurable_poissonMeasure.aemeasurable, slice, lintegral_map mT measurable_snd,
    ← lintegral_indicator (measurable_fst hb)]
  congr with z
  rw [Kernel.parallelComp_apply_prod, Kernel.id_apply, poissonMeasureKernel_apply,
    Measure.dirac_apply' _ hb]
  by_cases hz : z.1 ∈ B <;> simp [indicator, hz]

/-- **Truncated mixed Poisson identification with observed side information.** A pair $(U,R)$
may have any finite joint measure on an arbitrary measurable space times $[0,\infty)$. Keep
$U$ and replace the rate $R$ by a Poisson count drawn at that rate. Agreement of the two
joint observation measures for counts at least $k>0$ is equivalent to agreement of the
original joint measures on the whole positive-rate region. In particular the dependence
between side information and positive rates is recovered without regular conditional laws.

Source: W. Feller, [*On a General Class of “Contagious” Distributions*, §2, pp. 391–392](https://archive.org/details/sim_annals-of-mathematical-statistics_1943-12_14_4/page/392/mode/1up),
for scalar full-law identification. The marked upper-tail statement concerns finite joint
measures on an arbitrary mark space. -/
public theorem restrict_marked_poisson_eq_iff {A : Type*} [MeasurableSpace A]
    (μ ν : Measure (A × ℝ≥0)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k : ℕ} (hk : 0 < k) :
    (μ.bind ((Kernel.id : Kernel A A).parallelComp poissonMeasureKernel)).restrict
      (Prod.snd ⁻¹' Ici k) =
      (ν.bind ((Kernel.id : Kernel A A).parallelComp poissonMeasureKernel)).restrict
        (Prod.snd ⁻¹' Ici k) ↔
    μ.restrict (Prod.snd ⁻¹' Ioi 0) = ν.restrict (Prod.snd ⁻¹' Ioi 0) := by
  have rectangle {D : Type} [MeasurableSpace D] (ρ : Measure (A × D)) (S : Set D) {B : Set A}
      {T : Set D} (hb : MeasurableSet B) (ht : MeasurableSet T) :
      ρ.restrict (Prod.snd ⁻¹' S) (B ×ˢ T) = ρ (B ×ˢ (T ∩ S)) := by
    rw [Measure.restrict_apply (hb.prod ht)]; congr 1; ext; exact and_assoc
  have counts (ρ : Measure (A × ℝ≥0)) {B : Set A} (hb : MeasurableSet B) (T : Set ℕ) :
      (ρ.bind (obs A)).restrict (Prod.snd ⁻¹' Ici k) (B ×ˢ T) =
        (mix (slice ρ B)).restrict (Ici k) T := by
    rw [rectangle _ _ hb T.to_countable.measurableSet, rect _ hb,
      Measure.restrict_apply T.to_countable.measurableSet]
  have rates (ρ : Measure (A × ℝ≥0)) {B : Set A} (hb : MeasurableSet B)
      {T : Set ℝ≥0} (ht : MeasurableSet T) :
      ρ.restrict (Prod.snd ⁻¹' Ioi 0) (B ×ˢ T) = (slice ρ B).restrict (Ioi 0) T := by
    rw [rectangle _ _ hb ht, Measure.restrict_apply ht,
      slice_apply _ _ (ht.inter measurableSet_Ioi)]
  constructor
  · intro h; apply Measure.ext_prod; intro B T hb ht; rw [rates _ hb ht, rates _ hb ht]
    have e : (mix (slice μ B)).restrict (Ici k) = (mix (slice ν B)).restrict (Ici k) := by
      ext D _; rw [← counts _ hb D, ← counts _ hb D]; exact congrArg (· (B ×ˢ D)) h
    exact congrArg (· T) ((restrict_bind_poisson_eq_iff _ _ hk).1 e)
  · intro h; apply Measure.ext_prod; intro B T hb _; rw [counts _ hb, counts _ hb]
    have e : (slice μ B).restrict (Ioi 0) = (slice ν B).restrict (Ioi 0) := by
      ext D hD; rw [← rates _ hb hD, ← rates _ hb hD]; exact congrArg (· (B ×ˢ D)) h
    exact congrArg (· T) ((restrict_bind_poisson_eq_iff _ _ hk).2 e)

end ProbabilityTheory.PoissonMixture
