/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Variance
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMeanExplosionTimeEq
public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixation

import all Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
import all Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A single lineage in an incompletely dominant sweep

`lineageBeneficialProb_incomplete` proves the single-lineage limit of Ewing, Hermisson,
Pfaffelhuber and Rudolf (2011), Theorem 4, equation (4.5).
-/

@[expose] public section

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open MathlibExt.Biology.PopulationGenetics.Diffusion (diffusionGenerator)

section Helpers

private noncomputable abbrev sweepGenerator (α h : ℝ) :=
  diffusionGenerator (conditionedSweepDrift α h) (fun x => x * (1 - x))

private theorem selection_bounds {h x : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    min h (1 - h) ≤ h + x * (1 - 2 * h) ∧ h + x * (1 - 2 * h) ≤ 1 := by
  have he : h + x * (1 - 2 * h) = (1 - x) * h + x * (1 - h) := by ring
  rw [he]
  constructor
  · have h₀ := mul_le_mul_of_nonneg_left (min_le_left h (1 - h)) (sub_nonneg.2 hx.2)
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right h (1 - h)) hx.1
    linarith
  · have h₀ := mul_le_mul_of_nonneg_left hh.2.le (sub_nonneg.2 hx.2)
    have h₁ := mul_le_mul_of_nonneg_left (by linarith [hh.1] : 1 - h ≤ 1) hx.1
    linarith

private theorem scaleDensity_bounds {α h y x : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) x) :
    exp (-2 * α * x) ≤ sweepScaleDensity α h x ∧
      sweepScaleDensity α h x ≤ sweepScaleDensity α h y ∧ sweepScaleDensity α h y ≤ 1 := by
  have hmid : (x + y) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hmid₀ : y / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
  have hmid₁ : x / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm : 0 ≤ min h (1 - h) := le_min hh.1.le (sub_nonneg.2 hh.2.le)
  have h₀ := mul_le_mul_of_nonneg_left (selection_bounds hh hmid₁).2
    (mul_nonneg (by positivity : 0 ≤ 2 * α) hx.1)
  have h₁ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * α) (sub_nonneg.2 hy.2))
    (hm.trans (selection_bounds hh hmid).1)
  have h₂ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * α) hy.1)
    (hm.trans (selection_bounds hh hmid₀).1)
  simp only [sweepScaleDensity, exp_le_exp, exp_le_one_iff]
  exact ⟨by linear_combination h₀, by linear_combination h₁, by linear_combination h₂⟩

private theorem drift_bounds {α h x : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    sweepDrift α h x + (1 - x) * exp (-2 * α * x) ≤ conditionedSweepDrift α h x ∧
      conditionedSweepDrift α h x ≤ sweepDrift α h x + 1 := by
  rcases hx.1.eq_or_lt with rfl | hxp
  · simp [conditionedSweepDrift, sweepDrift]
  have hD := continuous_sweepScaleDensity α h
  have hs := sweepScale_pos α h hxp
  have hS₀ : x * sweepScaleDensity α h x ≤ sweepScale α h x := by
    simpa [sweepScale, mul_comm] using intervalIntegral.integral_mono_on (μ := volume) hx.1
      intervalIntegrable_const (hD.intervalIntegrable 0 x)
      (fun y hy => (scaleDensity_bounds hα hh hx hy).2.1)
  have hS₁ : sweepScale α h x ≤ x := by
    simpa [sweepScale] using intervalIntegral.integral_mono_on (μ := volume) hx.1
      (hD.intervalIntegrable 0 x) (intervalIntegrable_const (c := (1 : ℝ)))
      (fun y hy => (scaleDensity_bounds hα hh hx hy).2.2)
  have he := (scaleDensity_bounds hα hh hx (show x ∈ Icc 0 x from ⟨hx.1, le_rfl⟩)).1
  rw [conditionedSweepDrift, ite_eq_right hxp.ne']
  constructor
  · rw [add_le_add_iff_left, le_div_iff₀ hs]
    have h := mul_le_mul hS₁ he (exp_pos _).le hx.1
    nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hx.2)]
  · rw [add_le_add_iff_left, div_le_iff₀ hs, one_mul]
    calc
      x * (1 - x) * sweepScaleDensity α h x ≤ x * sweepScaleDensity α h x := by
        have hd : 0 ≤ x * sweepScaleDensity α h x := mul_nonneg hx.1 (exp_pos _).le
        nlinarith [mul_nonneg hd hx.1]
      _ ≤ _ := hS₀

private theorem sweepDrift_lower {α h x : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    α * min h (1 - h) * (x * (1 - x)) ≤ sweepDrift α h x := by
  unfold sweepDrift
  have ha := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  nlinarith [mul_le_mul_of_nonneg_left (selection_bounds hh hx).1 (mul_nonneg hα.le ha)]

private theorem conditionedDrift_nonneg {α h x : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ conditionedSweepDrift α h x := by
  have hm : 0 ≤ min h (1 - h) := le_min hh.1.le (sub_nonneg.2 hh.2.le)
  have hs := (mul_nonneg (mul_nonneg hα.le hm)
    (mul_nonneg hx.1 (sub_nonneg.2 hx.2))).trans (sweepDrift_lower hα hh hx)
  exact (add_nonneg hs (mul_nonneg (sub_nonneg.2 hx.2) (exp_pos _).le)).trans
    (drift_bounds hα hh hx).1

private theorem continuousOn_conditionedDrift (α h : ℝ) :
    ContinuousOn (conditionedSweepDrift α h) (Icc 0 1) := by
  have hs : Continuous (sweepScale α h) := continuous_iff_continuousAt.mpr fun x =>
    ((continuous_sweepScaleDensity α h).integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have hd : Continuous (sweepDrift α h) := by unfold sweepDrift; fun_prop
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx
  · have hl := (tendsto_conditionedSweepDrift_zero α h).1
    have h₀ : ContinuousWithinAt (conditionedSweepDrift α h) (Ioi 0) 0 := by
      simpa [ContinuousWithinAt, conditionedSweepDrift] using hl
    apply (continuousWithinAt_insert_self.mpr h₀).mono
    intro y hy
    rcases hy.1.eq_or_lt with h | h
    · exact mem_insert_iff.mpr (Or.inl h.symm)
    · exact mem_insert_iff.mpr (Or.inr h)
  · have hD := (continuous_sweepScaleDensity α h).continuousAt (x := x)
    have hN : ContinuousAt (fun y : ℝ => y * (1 - y) * sweepScaleDensity α h y) x :=
      (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).mul hD
    have hc := hd.continuousAt.add (hN.div hs.continuousAt (sweepScale_pos α h hx).ne')
    apply hc.continuousWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy
      simp [conditionedSweepDrift, (show y ≠ 0 from (mem_Ioi.mp hy).ne')]
    · simp [conditionedSweepDrift, hx.ne']

section Expectations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {b : ℝ → ℝ}

private noncomputable def meanObservable (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ)
    (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, f (X (Real.toNNReal t) ω) ∂μ

private theorem measurable_path (hX : IsWrightFisherDriftSolution b ℱ μ X) :
    Measurable fun q : ℝ × Ω => X (Real.toNNReal q.1) q.2 :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => (hX.2.1 ω).comp continuous_real_toNNReal)
    (fun t => ((hX.2.2.1 (Real.toNNReal t)).mono (ℱ.le _)).measurable)

private theorem continuous_clamp (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    Continuous fun x : ℝ => f (max 0 (min 1 x)) := by
  apply hf.comp_continuous (by fun_prop)
  exact fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clamp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right hx.2, max_eq_right hx.1]

private theorem integrable_observable [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (t : ℝ) :
    Integrable (fun ω => f (X (Real.toNNReal t) ω)) μ := by
  let g := fun x : ℝ => f (max 0 (min 1 x))
  have he (ω : Ω) : g (X (Real.toNNReal t) ω) = f (X (Real.toNNReal t) ω) := by
    simp only [g, clamp_eq (hX.1 _ _)]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (Integrable.of_bound (f := fun ω => g (X (Real.toNNReal t) ω))
    ((continuous_clamp f hf).measurable.comp
      (((hX.2.2.1 (Real.toNNReal t)).mono (ℱ.le _)).measurable)).aestronglyMeasurable C
    (ae_of_all _ fun ω => ?_)).congr (ae_of_all _ he)
  rw [he]
  exact hC _ (hX.1 _ _)

private theorem continuous_mean [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) : Continuous (meanObservable μ X f) := by
  let g := fun x : ℝ => f (max 0 (min 1 x))
  have hg := continuous_clamp f hf
  have he (s : ℝ) (ω : Ω) : g (X (Real.toNNReal s) ω) = f (X (Real.toNNReal s) ω) := by
    simp only [g, clamp_eq (hX.1 _ _)]
  have hh : meanObservable μ X g = meanObservable μ X f :=
    funext fun s => integral_congr_ae (ae_of_all _ (he s))
  rw [← hh]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun s => (integrable_observable hX hg.continuousOn s).1)
    (Eventually.of_forall fun s => ae_of_all _ fun ω => ?_)
    (integrable_const C) (ae_of_all _ fun ω => ?_)
  · rw [he]
    exact hC _ (hX.1 _ _)
  · exact (hg.comp ((hX.2.1 ω).comp continuous_real_toNNReal)).continuousAt

private theorem integral_mean_swap [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, (∫ r in (0 : ℝ)..t, g (X (Real.toNNReal r) ω)) ∂μ) =
      ∫ r in (0 : ℝ)..t, meanObservable μ X g r := by
  let g' := fun x : ℝ => g (max 0 (min 1 x))
  have he (r : ℝ) (ω : Ω) : g' (X (Real.toNNReal r) ω) = g (X (Real.toNNReal r) ω) := by
    simp only [g', clamp_eq (hX.1 _ _)]
  have J : Integrable (fun q : ℝ × Ω => g' (X (Real.toNNReal q.1) q.2))
      ((volume.restrict (Ioc (0 : ℝ) t)).prod μ) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    exact Integrable.of_bound ((continuous_clamp g hg).measurable.comp
      (measurable_path hX)).aestronglyMeasurable B
      (ae_of_all _ fun q => (he q.1 q.2).symm ▸ hB _ (hX.1 _ _))
  simp only [intervalIntegral.integral_of_le ht, meanObservable]
  simpa only [he] using (integral_integral_swap
    (f := fun ω r => g' (X (Real.toNNReal r) ω)) J.swap)

private theorem continuousOn_generator (hb : ContinuousOn b (Icc 0 1))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContinuousOn (diffusionGenerator b (fun x => x * (1 - x)) f) (Icc 0 1) := by
  have hd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).1 hf |>.2.2
  have hdd : Continuous (deriv (deriv f)) := hd.continuous_deriv le_rfl
  have h : Continuous fun x : ℝ => x * (1 - x) / 2 * deriv (deriv f) x := by fun_prop
  exact h.continuousOn.add (hb.mul hd.continuous.continuousOn)

private theorem dynkin [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) (hb : ContinuousOn b (Icc 0 1))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, meanObservable μ X
        (diffusionGenerator b (fun x => x * (1 - x)) f) r) =
      meanObservable μ X f t - meanObservable μ X f 0 := by
  let F := fun ω => f (X (Real.toNNReal t) ω) - f (X 0 ω)
  let G := fun ω => ∫ r in (0 : ℝ)..t,
    diffusionGenerator b (fun x => x * (1 - x)) f (X (Real.toNNReal r) ω)
  have hM := hX.2.2.2 f hf
  have hmean := hM.setIntegral_eq (zero_le (a := Real.toNNReal t)) MeasurableSet.univ
  simp only [setIntegral_univ, NNReal.coe_zero, intervalIntegral.integral_same,
    sub_self, integral_zero, Real.coe_toNNReal _ ht] at hmean
  have hFt := integrable_observable hX hf.continuous.continuousOn t
  have hF₀ := integrable_observable hX hf.continuous.continuousOn 0
  have hF : Integrable F μ := hFt.sub (by simpa only [Real.toNNReal_zero] using hF₀)
  have hFG : Integrable (fun ω => F ω - G ω) μ := by
    simpa only [F, G, Real.coe_toNNReal _ ht] using hM.integrable (Real.toNNReal t)
  rw [← integral_mean_swap hX (continuousOn_generator hb hf) ht]
  change (∫ ω, G ω ∂μ) = _
  have he : G = fun ω => F ω - (F ω - G ω) := funext fun _ => by ring
  conv_lhs => rw [he]
  rw [integral_sub hF hFG]
  change (∫ ω, F ω ∂μ) - _ = _
  have hz : (∫ ω, F ω - G ω ∂μ) = 0 := hmean.symm
  rw [hz, sub_zero]
  simpa only [F, meanObservable, Real.toNNReal_zero] using
    integral_sub hFt (show Integrable (fun ω => f (X 0 ω)) μ by simpa using hF₀)

private theorem hasDerivAt_mean [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) (hb : ContinuousOn b (Icc 0 1))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (meanObservable μ X f)
      (meanObservable μ X (diffusionGenerator b (fun x => x * (1 - x)) f) t) t := by
  have hc := continuous_mean hX (continuousOn_generator hb hf)
  apply ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const
    (meanObservable μ X f 0)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [dynkin hX hb hf (mem_Ioi.mp hs).le, sub_add_cancel]

private theorem generator_id (b : ℝ → ℝ) :
    diffusionGenerator b (fun x => x * (1 - x)) id = b := by
  funext x
  simp [diffusionGenerator, deriv_id]

private theorem mean_mem_Icc [IsProbabilityMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) (t : ℝ) :
    meanObservable μ X id t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun ω => (hX.1 _ ω).1), ?_⟩
  calc
    meanObservable μ X id t ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
      integral_mono (integrable_observable hX continuous_id.continuousOn t)
        (integrable_const _) (fun ω => (hX.1 _ ω).2)
    _ = 1 := by simp

private theorem mean_mono [IsFiniteMeasure μ]
    (hX : IsWrightFisherDriftSolution b ℱ μ X) (hb : ContinuousOn b (Icc 0 1))
    (hb₀ : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ b x) :
    MonotoneOn (meanObservable μ X id) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_mean hX continuous_id.continuousOn).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    exact (hasDerivAt_mean hX hb contDiff_id ht).differentiableAt.differentiableWithinAt
  intro t ht
  rw [interior_Ici] at ht
  rw [(hasDerivAt_mean hX hb contDiff_id ht).deriv, generator_id]
  exact integral_nonneg (fun ω => hb₀ _ (hX.1 _ ω))

private noncomputable def earlyObservable (c x : ℝ) := 1 - exp (-(c * x))

private theorem generator_early {α h x : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    sweepGenerator α h (earlyObservable (2 / h)) x ≤
      (α * h) * earlyObservable (2 / h) x + 2 / h := by
  set c := 2 / h with hc
  have hc₀ : 0 < c := div_pos (by norm_num) hh.1
  have h₁ (y : ℝ) : HasDerivAt (earlyObservable c) (c * exp (-(c * y))) y := by
    unfold earlyObservable
    convert (((hasDerivAt_id' y).const_mul c).neg.exp).const_sub 1 using 1
    simp only [Pi.neg_apply]
    ring
  have h₂ : HasDerivAt (deriv (earlyObservable c)) (-(c ^ 2) * exp (-(c * x))) x := by
    simp_rw [funext fun y => (h₁ y).deriv]
    convert (((hasDerivAt_id' x).const_mul c).neg.exp).const_mul c using 1
    simp only [Pi.neg_apply]
    ring
  have ha : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have hd : sweepDrift α h x ≤ α * (h + x) * x := by
    unfold sweepDrift
    have hq : h + x * (1 - 2 * h) ≤ h + x := by nlinarith [mul_nonneg hh.1.le hx.1]
    have hq₀ : 0 ≤ h + x := by linarith [hh.1, hx.1]
    calc
      _ = (α * (x * (1 - x))) * (h + x * (1 - 2 * h)) := by ring
      _ ≤ (α * (x * (1 - x))) * (h + x) :=
        mul_le_mul_of_nonneg_left hq (mul_nonneg hα.le ha)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hα.le hq₀) hx.1) hx.1]
  have he : exp (-(c * x)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc₀.le hx.1))
  have hquad := quadratic_le_exp_of_nonneg (mul_nonneg hc₀.le hx.1)
  have hquad' : 1 + c * x * (h + x) / h ≤ exp (c * x) := by
    have heq : 1 + c * x * (h + x) / h = 1 + c * x + (c * x) ^ 2 / 2 := by
      rw [hc]
      field_simp [hh.1.ne']
      ring
    rw [heq]
    linarith
  have hp : c * x * (h + x) ≤ h * (exp (c * x) - 1) := by
    have := (div_le_iff₀ hh.1).1 (show c * x * (h + x) / h ≤ exp (c * x) - 1 by linarith)
    linarith
  have hexp : exp (c * x) * exp (-(c * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hmain := mul_le_mul_of_nonneg_right hp (mul_nonneg hα.le (exp_pos (-(c * x))).le)
  have hrewrite := congrArg (fun z : ℝ => α * h * z) hexp
  have hd' := mul_le_mul_of_nonneg_right ((drift_bounds hα hh hx).2.trans (add_le_add_left hd 1))
    (mul_nonneg hc₀.le (exp_pos (-(c * x))).le)
  have hd'' := mul_le_mul_of_nonneg_left he hc₀.le
  calc
    sweepGenerator α h (earlyObservable c) x ≤
        conditionedSweepDrift α h x * (c * exp (-(c * x))) := by
      unfold sweepGenerator diffusionGenerator
      rw [(h₁ x).deriv, h₂.deriv]
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg c)) (exp_pos _).le))
    _ ≤ α * h * earlyObservable c x + c := by
      unfold earlyObservable
      linarith only [show conditionedSweepDrift α h x * (c * exp (-(c * x))) ≤
        (α * (h + x) * x + 1) * (c * exp (-(c * x))) from hd', hmain, hrewrite, hd'']

private theorem mean_early_bound [IsProbabilityMeasure μ] {α h t : ℝ}
    (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X)
    (hX₀ : ∀ᵐ ω ∂μ, X 0 ω = 0) (ht : 0 ≤ t) :
    meanObservable μ X id t ≤ exp (2 / h) / (α * h) * exp (α * h * t) := by
  set c := 2 / h with hc
  set k := α * h with hk
  have hc₀ : 0 < c := div_pos (by norm_num) hh.1
  have hk₀ : 0 < k := mul_pos hα hh.1
  let U := meanObservable μ X (earlyObservable c)
  have hf : ContDiff ℝ 2 (earlyObservable c) := by unfold earlyObservable; fun_prop
  have hb := continuousOn_conditionedDrift α h
  have hU₀ : U 0 = 0 := by
    unfold U meanObservable
    simp only [Real.toNNReal_zero]
    rw [integral_congr_ae (hX₀.mono fun ω hω => show earlyObservable c (X 0 ω) = 0 by
      simp [earlyObservable, hω]), integral_zero]
  have hU' {s : ℝ} (hs : 0 < s) : deriv U s ≤ k * U s + c := by
    rw [(hasDerivAt_mean hX hb hf hs).deriv]
    have hi := integral_mono (integrable_observable hX (continuousOn_generator hb hf) s)
      (((integrable_observable hX hf.continuous.continuousOn s).const_mul k).add
        (integrable_const c)) fun ω => generator_early hα hh (hX.1 (Real.toNNReal s) ω)
    simpa only [U, meanObservable, Pi.add_apply, integral_add
      ((integrable_observable hX hf.continuous.continuousOn s).const_mul k) (integrable_const c),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] using hi
  have hAnt : AntitoneOn (fun s => exp (-(k * s)) * (U s + c / k)) (Ici 0) := by
    have hU : Continuous U := continuous_mean hX hf.continuous.continuousOn
    have hE (s : ℝ) : HasDerivAt (fun r => exp (-(k * r))) (exp (-(k * s)) * -k) s := by
      simpa only [Pi.neg_apply, mul_one] using ((hasDerivAt_id' s).const_mul k).neg.exp
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
    · intro s hs
      rw [interior_Ici] at hs
      have hd := (hE s).mul ((hasDerivAt_mean hX hb hf hs).add_const (c / k))
      exact hd.differentiableAt.differentiableWithinAt
    intro s hs
    rw [interior_Ici] at hs
    have hD := (hasDerivAt_mean hX hb hf hs)
    change HasDerivAt U _ s at hD
    have hd := ((hE s).mul (hD.add_const (c / k))).deriv
    change deriv (fun r => exp (-(k * r)) * (U r + c / k)) s = _ at hd
    rw [hd, ← hD.deriv]
    have hck : k * (c / k) = c := by field_simp
    calc
      _ = exp (-(k * s)) * (deriv U s - (k * U s + c)) := by
        linear_combination -exp (-(k * s)) * hck
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (hU' hs))
  have hUle := hAnt (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  simp only [mul_zero, neg_zero, exp_zero, one_mul, hU₀, zero_add] at hUle
  have hUle' : U t ≤ c / k * exp (k * t) := by
    have he := mul_le_mul_of_nonneg_left hUle (exp_pos (k * t)).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at he
    nlinarith [div_pos hc₀ hk₀]
  have hpoint : ∀ x ∈ Icc (0 : ℝ) 1, (c * exp (-c)) * x ≤ earlyObservable c x := by
    intro x hx
    have he₁ : exp (-c) ≤ exp (-(c * x)) := by
      exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx.2 hc₀.le])
    have he₂ := add_one_le_exp (c * x)
    have he₃ := mul_le_mul_of_nonneg_right he₂ (exp_pos (-(c * x))).le
    rw [← exp_add, add_neg_cancel, exp_zero] at he₃
    unfold earlyObservable
    nlinarith [mul_le_mul_of_nonneg_left he₁ (mul_nonneg hc₀.le hx.1)]
  have hm := integral_mono ((integrable_observable hX continuous_id.continuousOn t).const_mul
    (c * exp (-c))) (integrable_observable hX hf.continuous.continuousOn t)
    (fun ω => hpoint _ (hX.1 (Real.toNNReal t) ω))
  simp only [integral_const_mul] at hm
  apply (le_of_mul_le_mul_left (a := c * exp (-c)) _ (by positivity))
  calc
    _ ≤ U t := hm
    _ ≤ c / k * exp (k * t) := hUle'
    _ = _ := by
      calc
        _ = c / k * exp (k * t) * (exp (-c) * exp c) := by
          rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
        _ = _ := by ring

private noncomputable def radius (δ x : ℝ) : ℝ := √(x ^ 2 + δ ^ 2)

private theorem radius_pos {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : 0 < radius δ x := by
  unfold radius
  exact sqrt_pos.2 (by positivity)

private theorem radius_sq (δ x : ℝ) : radius δ x ^ 2 = x ^ 2 + δ ^ 2 :=
  sq_sqrt (by positivity)

private theorem abs_lt_radius {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : |x| < radius δ x := by
  by_contra! h
  nlinarith [pow_le_pow_left₀ (radius_pos hδ x).le h 2, sq_abs x, radius_sq δ x]

private theorem radius_ge {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : δ ≤ radius δ x := by
  by_contra! h
  nlinarith [pow_lt_pow_left₀ h (radius_pos hδ x).le (by decide : 2 ≠ 0),
    radius_sq δ x, sq_nonneg x]

private theorem radius_le {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) : radius δ x ≤ x + δ := by
  by_contra! h
  nlinarith [pow_lt_pow_left₀ h (add_nonneg hx hδ.le) (by decide : 2 ≠ 0),
    radius_sq δ x, mul_nonneg hx hδ.le]

private theorem contDiff_radius {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (radius δ) := by
  unfold radius
  exact (show ContDiff ℝ 2 (fun x : ℝ => x ^ 2 + δ ^ 2) by fun_prop).sqrt
    (fun _ => by positivity)

private theorem hasDerivAt_radius {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (radius δ) (x / radius δ x) x := by
  have hd := (((hasDerivAt_pow 2 x).add_const (δ ^ 2)).sqrt (by positivity : x ^ 2 + δ ^ 2 ≠ 0))
  change HasDerivAt (fun y => √(y ^ 2 + δ ^ 2)) (x / radius δ x) x
  convert hd using 1
  norm_num
  change x / radius δ x = 2 * x / (2 * radius δ x)
  ring

private noncomputable def logObservable (δ x : ℝ) := log (x + radius δ x)

private noncomputable def reciprocalObservable (δ x : ℝ) := (radius δ x - x) / δ

private theorem contDiff_logObservable {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (logObservable δ) := by
  unfold logObservable
  refine (contDiff_id.add (contDiff_radius hδ)).log fun x => ?_
  have hx := (abs_lt.mp (abs_lt_radius hδ x)).1
  change x + radius δ x ≠ 0
  exact ne_of_gt (by linarith)

private theorem contDiff_reciprocalObservable {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 2 (reciprocalObservable δ) :=
  ((contDiff_radius hδ).sub contDiff_id).div_const δ

private theorem log_deriv {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (logObservable δ) (1 / radius δ x) x := by
  have hx := (abs_lt.mp (abs_lt_radius hδ x)).1
  have hd := ((hasDerivAt_id' x).add (hasDerivAt_radius hδ x)).log
    (show x + radius δ x ≠ 0 from ne_of_gt (by linarith))
  change HasDerivAt (fun y => log (y + radius δ y)) _ x
  convert hd using 1
  · change 1 / radius δ x = (1 + x / radius δ x) / (x + radius δ x)
    field_simp [(radius_pos hδ x).ne', show x + radius δ x ≠ 0 from ne_of_gt (by linarith)]
    ring

private theorem log_generator {α h δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    sweepGenerator α h (logObservable δ) x =
      conditionedSweepDrift α h x / radius δ x - x * (1 - x) * x / (2 * radius δ x ^ 3) := by
  have h₁ := log_deriv hδ x
  have h₂ : HasDerivAt (deriv (logObservable δ)) (-x / radius δ x ^ 3) x := by
    rw [show deriv (logObservable δ) = fun y => 1 / radius δ y from
      funext fun y => (log_deriv hδ y).deriv]
    convert (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_radius hδ x)
      (radius_pos hδ x).ne' using 1
    field_simp [(radius_pos hδ x).ne']
    ring
  unfold sweepGenerator diffusionGenerator
  rw [h₁.deriv, h₂.deriv]
  ring

private theorem reciprocal_deriv {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (reciprocalObservable δ) (-(reciprocalObservable δ x / radius δ x)) x := by
  change HasDerivAt (fun y => (radius δ y - y) / δ) _ x
  convert ((hasDerivAt_radius hδ x).sub (hasDerivAt_id' x)).div_const δ using 1
  change -((radius δ x - x) / δ / radius δ x) = (x / radius δ x - 1) / δ
  field_simp [(radius_pos hδ x).ne', hδ.ne']
  ring

private theorem reciprocal_mul {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (radius δ x + x) * reciprocalObservable δ x = δ := by
  unfold reciprocalObservable
  field_simp [hδ.ne']
  nlinarith only [radius_sq δ x]

private theorem reciprocal_generator {α h δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    -sweepGenerator α h (reciprocalObservable δ) x =
      (reciprocalObservable δ x / radius δ x) *
        (conditionedSweepDrift α h x -
          (x * (1 - x)) * (radius δ x + x) / (2 * radius δ x ^ 2)) := by
  have h₁ := reciprocal_deriv hδ x
  have h₂ : HasDerivAt (deriv (reciprocalObservable δ)) (δ / radius δ x ^ 3) x := by
    have hfun : deriv (reciprocalObservable δ) = fun y => (y / radius δ y - 1) / δ := by
      ext y
      rw [(reciprocal_deriv hδ y).deriv]
      unfold reciprocalObservable
      field_simp [(radius_pos hδ y).ne']
      ring
    rw [hfun]
    convert ((((hasDerivAt_id' x).div (hasDerivAt_radius hδ x) (radius_pos hδ x).ne').sub_const
      1).div_const δ) using 1
    field_simp [(radius_pos hδ x).ne', hδ.ne']
    nlinarith only [radius_sq δ x]
  unfold sweepGenerator diffusionGenerator
  rw [h₁.deriv, h₂.deriv]
  field_simp [(radius_pos hδ x).ne']
  linear_combination (x * (1 - x)) * reciprocal_mul hδ x

private theorem drift_div_radius_lower {α h x : ℝ} (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    let m := min h (1 - h)
    let δ := 2 / (α * m)
    let c := m / 4 * exp (-4 / m)
    c * α * (1 - x) ≤ conditionedSweepDrift α h x / radius δ x := by
  dsimp only
  set m := min h (1 - h)
  set δ := 2 / (α * m)
  set c := m / 4 * exp (-4 / m)
  have hm : 0 < m := lt_min hh.1 (sub_pos.2 hh.2)
  have hδ : 0 < δ := by positivity
  have hδeq : α * m * δ = 2 := by dsimp [δ]; field_simp
  have h₀ := (drift_bounds hα hh hx).1
  have h₁ := sweepDrift_lower hα hh hx
  have hx₁ := sub_nonneg.2 hx.2
  have hq : 0 ≤ α * m * (x * (1 - x)) :=
    mul_nonneg (mul_nonneg hα.le hm.le) (mul_nonneg hx.1 hx₁)
  have hc : c ≤ m / 2 := by
    have he : exp (-4 / m) ≤ 1 :=
      exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm.le)
    have := mul_le_mul_of_nonneg_left he (show 0 ≤ m / 4 by positivity)
    dsimp [c]
    linarith
  have hr := radius_le hδ hx.1
  apply (le_div_iff₀ (radius_pos hδ x)).2
  rcases le_total δ x with h | h
  · have h' : c * radius δ x ≤ m * x := by
      calc
        _ ≤ (m / 2) * radius δ x := mul_le_mul_of_nonneg_right hc (radius_pos hδ x).le
        _ ≤ (m / 2) * (x + δ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h hm.le]
    have := mul_le_mul_of_nonneg_right h' (show 0 ≤ α * (1 - x) by positivity)
    nlinarith [mul_nonneg hx₁ (exp_pos (-2 * α * x)).le]
  · have h' : exp (-4 / m) ≤ exp (-2 * α * x) := by
      apply exp_le_exp.mpr
      have he : -4 / m = -2 * α * δ := by dsimp [δ]; field_simp; ring
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left h hα.le]
    have h'' : (m / 4) * α * radius δ x ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show radius δ x ≤ 2 * δ by linarith)
        (show 0 ≤ (m / 4) * α by positivity)
      linarith only [this, hδeq]
    dsimp [c]
    have hq' : 0 ≤ sweepDrift α _ x := hq.trans h₁
    nlinarith only [h₀, hq', mul_le_mul_of_nonneg_right h' hx₁,
      mul_le_mul_of_nonneg_right h'' (mul_nonneg (exp_pos (-4 / m)).le hx₁)]

-- The logarithm measures the low-frequency phase. The reciprocal term absorbs its error
-- near the entrance boundary, where the diffusion term is comparable to the selection drift.
private theorem occupation_generator_bound {α h x : ℝ} (hα : 0 < α)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    let m := min h (1 - h)
    let δ := 2 / (α * m)
    let c := m / 4 * exp (-4 / m)
    α * h * (1 - x) ≤ sweepGenerator α h (logObservable δ) x +
      conditionedSweepDrift α h x / m +
      (2 * (h + m / 2) / c) * (-sweepGenerator α h (reciprocalObservable δ) x) := by
  dsimp only
  set m := min h (1 - h)
  set δ := 2 / (α * m)
  set c := m / 4 * exp (-4 / m)
  set r := radius δ x
  set g := reciprocalObservable δ x
  set b := conditionedSweepDrift α h x
  have hm : 0 < m := lt_min hh.1 (sub_pos.2 hh.2)
  have hδ : 0 < δ := by positivity
  have hc : 0 < c := by positivity
  have hr : 0 < r := radius_pos hδ x
  have hxr : x ≤ r := (le_abs_self x).trans (abs_lt_radius hδ x).le
  have hdr : δ ≤ r := radius_ge hδ x
  have hg : 0 ≤ g := div_nonneg (sub_nonneg.mpr hxr) hδ.le
  have hgδ : (r + x) * g = δ := reciprocal_mul hδ x
  have hδinv : 1 / δ = α * m / 2 := by dsimp [δ]; field_simp
  have hx₁ := sub_nonneg.2 hx.2
  have h₀ : α * m * (x * (1 - x)) ≤ b := by
    have hb := (drift_bounds hα hh hx).1
    exact (sweepDrift_lower hα hh hx).trans
      ((le_add_of_nonneg_right (mul_nonneg hx₁ (exp_pos _).le)).trans hb)
  have h₁ : c * α * (1 - x) ≤ b / r := drift_div_radius_lower hα hh hx
  have hdiff : x * (1 - x) * (r + x) / (2 * r ^ 2) ≤ b / 2 := by
    have hi : 1 / r ≤ α * m / 2 := (one_div_le_one_div_of_le hδ hdr).trans_eq hδinv
    have hi' := mul_le_mul_of_nonneg_left hi (mul_nonneg hx.1 hx₁)
    have hj : (r + x) / (2 * r ^ 2) ≤ 1 / r := by
      field_simp [hr.ne']
      nlinarith [mul_le_mul_of_nonneg_left hxr hr.le]
    rw [mul_div_assoc]
    have hj' := mul_le_mul_of_nonneg_left hj (mul_nonneg hx.1 hx₁)
    linarith
  have hrec : (c / 2) * α * (1 - x) * g ≤ -sweepGenerator α h (reciprocalObservable δ) x := by
    rw [reciprocal_generator hδ]
    change _ ≤ g / r * (b - x * (1 - x) * (r + x) / (2 * r ^ 2))
    calc
      _ ≤ (b / r / 2) * g := by nlinarith [mul_le_mul_of_nonneg_right h₁ hg]
      _ = (g / r) * (b / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hg hr.le)
  have hnoise : x * (1 - x) * x / (2 * r ^ 3) ≤ (α * m / 2) * (1 - x) * g := by
    have hj : x / r ≤ 1 := (div_le_one hr).2 hxr
    have hj₀ : 0 ≤ x / r := div_nonneg hx.1 hr.le
    have hk : 1 / (2 * r) ≤ g / δ := by
      have he : g / δ = 1 / (r + x) := by
        apply (eq_div_iff (show r + x ≠ 0 from (add_pos_of_pos_of_nonneg hr hx.1).ne')).2
        field_simp [hδ.ne']
        linarith only [hgδ]
      rw [he]
      exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hr hx.1) (by linarith)
    calc
      _ = (x / r) ^ 2 * ((1 - x) * (1 / (2 * r))) := by field_simp
      _ ≤ 1 * ((1 - x) * (1 / (2 * r))) :=
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ hj₀ hj 2) (by positivity)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hk hx₁
        have he : g / δ = (α * m / 2) * g := by rw [div_eq_mul_inv, ← one_div, hδinv, mul_comm]
        rw [he] at this
        linarith
  have hfrac : 1 - g ≤ x / r := by
    have he : 1 - x / r = δ / r * g := by
      dsimp [g, reciprocalObservable]
      change 1 - x / r = δ / r * ((r - x) / δ)
      field_simp
    nlinarith [mul_le_mul_of_nonneg_right ((div_le_one hr).2 hdr) hg]
  have hsel : α * h * (1 - x) - α * x * (1 - x) - α * h * (1 - x) * g ≤ b / r := by
    have hlin : -1 ≤ 1 - 2 * h := by linarith [hh.2]
    have hq : h - x ≤ h + x * (1 - 2 * h) := by nlinarith [mul_le_mul_of_nonneg_left hlin hx.1]
    have hp : 0 ≤ x / r := div_nonneg hx.1 hr.le
    have hs : sweepDrift α h x / r ≤ b / r :=
      div_le_div_of_nonneg_right ((le_add_of_nonneg_right
        (mul_nonneg hx₁ (exp_pos (-2 * α * x)).le)).trans (drift_bounds hα hh hx).1) hr.le
    have he : sweepDrift α h x / r =
        (α * (1 - x)) * ((h + x * (1 - 2 * h)) * (x / r)) := by unfold sweepDrift; ring
    rw [he] at hs
    have hq' : h * (1 - g) - x ≤ (h + x * (1 - 2 * h)) * (x / r) := by
      nlinarith [mul_le_mul_of_nonneg_right hq hp,
        mul_le_mul_of_nonneg_left hfrac hh.1.le,
        mul_le_mul_of_nonneg_left ((div_le_one hr).2 hxr) hx.1]
    nlinarith [mul_le_mul_of_nonneg_left hq' (mul_nonneg hα.le hx₁)]
  rw [log_generator hδ]
  have hd : α * x * (1 - x) ≤ b / m := by
    apply (le_div_iff₀ hm).2
    linarith only [h₀]
  have hp : 0 ≤ 2 * (h + m / 2) / c := have := hh.1; by positivity
  have he : (2 * (h + m / 2) / c) * (c / 2) = h + m / 2 := by field_simp
  have hrec' := mul_le_mul_of_nonneg_left hrec hp
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, he] at hrec'
  change _ ≤ b / r - x * (1 - x) * x / (2 * r ^ 3) + b / m + _
  linarith only [hrec', hsel, hnoise, hd]

private theorem mean_occupation_bound {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∀ {α : ℝ}, 1 ≤ α → ∀ {ℱ : Filtration ℝ≥0 mΩ}
      {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : ℝ≥0 → Ω → ℝ},
      IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X →
      (∀ᵐ ω ∂μ, X 0 ω = 0) → ∀ {t : ℝ}, 0 ≤ t →
      α * h * (∫ r in (0 : ℝ)..t, (1 - meanObservable μ X id r)) ≤ log α + C := by
  set m := min h (1 - h)
  set c := m / 4 * exp (-4 / m)
  set K := 2 * (h + m / 2) / c
  have hm : 0 < m := lt_min hh.1 (sub_pos.2 hh.2)
  have hc : 0 < c := by positivity
  have hK : 0 ≤ K := have := hh.1; by positivity
  refine ⟨log (m + 1) + 1 / m + K, ?_⟩
  intro α hα ℱ μ hμ X hX hX₀ t ht
  have hα₀ : 0 < α := zero_lt_one.trans_le hα
  set δ := 2 / (α * m)
  have hδ : 0 < δ := by positivity
  let F := logObservable δ
  let G := reciprocalObservable δ
  let b := conditionedSweepDrift α h
  have hF := contDiff_logObservable hδ
  have hG := contDiff_reciprocalObservable hδ
  have hb := continuousOn_conditionedDrift α h
  have hT := continuous_mean hX (continuousOn_generator hb hF)
  have hV := continuous_mean hX (continuousOn_generator hb hG)
  have hB := continuous_mean hX hb
  have hM := continuous_mean hX continuous_id.continuousOn
  have hpt (r : ℝ) :
      α * h * (1 - meanObservable μ X id r) ≤
        meanObservable μ X (sweepGenerator α h F) r +
          meanObservable μ X b r / m - K * meanObservable μ X (sweepGenerator α h G) r := by
    have hi := integrable_observable hX continuous_id.continuousOn r
    have hf : Integrable (fun ω => sweepGenerator α h F (X (Real.toNNReal r) ω)) μ :=
      integrable_observable hX (continuousOn_generator hb hF) r
    have hg : Integrable (fun ω => sweepGenerator α h G (X (Real.toNNReal r) ω)) μ :=
      integrable_observable hX (continuousOn_generator hb hG) r
    have hd : Integrable (fun ω => b (X (Real.toNNReal r) ω)) μ := integrable_observable hX hb r
    have hleft := ((integrable_const (1 : ℝ)).sub hi).const_mul (α * h)
    have hright := (hf.add (hd.div_const m)).sub (hg.const_mul K)
    have hmeanle := integral_mono
      (f := fun ω => α * h * (1 - id (X (Real.toNNReal r) ω)))
      (g := fun ω => sweepGenerator α h F (X (Real.toNNReal r) ω) +
        b (X (Real.toNNReal r) ω) / m - K * sweepGenerator α h G (X (Real.toNNReal r) ω))
      hleft hright fun ω => by
        have hp := occupation_generator_bound hα₀ hh (hX.1 (Real.toNNReal r) ω)
        dsimp only [Pi.sub_apply, Pi.add_apply, id] at hp ⊢
        linarith only [hp]
    have hplus : Integrable (fun ω => sweepGenerator α h F (X (Real.toNNReal r) ω) +
        b (X (Real.toNNReal r) ω) / m) μ := hf.add (hd.div_const m)
    rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hi,
      integral_sub hplus (hg.const_mul K), integral_add hf (hd.div_const m),
      integral_const_mul, integral_div, integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hmeanle
    exact hmeanle
  have hP : Continuous (fun r => meanObservable μ X (sweepGenerator α h F) r +
      meanObservable μ X b r / m) := hT.add (hB.div_const m)
  have hQ : Continuous (fun r => K * meanObservable μ X (sweepGenerator α h G) r) :=
    hV.const_mul K
  have hi₀ := intervalIntegral.integral_mono_on (μ := volume) ht
    (f := fun r => α * h * (1 - meanObservable μ X id r))
    (g := fun r => (meanObservable μ X (sweepGenerator α h F) r +
      meanObservable μ X b r / m) - K * meanObservable μ X (sweepGenerator α h G) r)
    (((continuous_const.sub hM).const_mul (α * h)).intervalIntegrable 0 t)
    ((hP.sub hQ).intervalIntegrable 0 t) (fun r _ => hpt r)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (hP.intervalIntegrable 0 t) (hQ.intervalIntegrable 0 t),
    intervalIntegral.integral_add
      (show IntervalIntegrable (meanObservable μ X (sweepGenerator α h F)) volume 0 t from
        hT.intervalIntegrable 0 t)
      (show IntervalIntegrable (fun r => meanObservable μ X b r / m) volume 0 t from
        (hB.div_const m).intervalIntegrable 0 t),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    dynkin hX hb hF ht, dynkin hX hb hG ht] at hi₀
  have hid := dynkin hX hb contDiff_id ht
  rw [generator_id] at hid
  rw [hid] at hi₀
  have hstart (f : ℝ → ℝ) : meanObservable μ X f 0 = f 0 := by
    simp only [meanObservable, Real.toNNReal_zero]
    rw [integral_congr_ae (hX₀.mono fun ω hω => congrArg f hω), integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  simp only [hstart, id] at hi₀
  have hf₀ : logObservable δ 0 = log δ := by
    simp [logObservable, radius, sqrt_sq hδ.le]
  have hg₀ : reciprocalObservable δ 0 = 1 := by
    simp [reciprocalObservable, radius, sqrt_sq hδ.le, hδ.ne']
  have hg₁ : 0 ≤ meanObservable μ X G t := integral_nonneg fun ω =>
    div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (abs_lt_radius hδ _).le)) hδ.le
  have hf₁ : meanObservable μ X F t ≤ log (2 + δ) := by
    calc
      _ ≤ ∫ _ : Ω, log (2 + δ) ∂μ := integral_mono
        (integrable_observable hX hF.continuous.continuousOn t) (integrable_const _) fun ω => by
          have hx := hX.1 (Real.toNNReal t) ω
          have hr := radius_le hδ hx.1
          exact log_le_log (add_pos_of_nonneg_of_pos hx.1 (radius_pos hδ _))
            (by linarith [hx.2])
      _ = _ := by simp
  have heq : log (2 + δ) - log δ = log (α * m + 1) := by
    rw [← log_div (by positivity : (2 + δ) ≠ 0) hδ.ne']
    congr 1
    dsimp [δ]
    field_simp
  have hlog : log (α * m + 1) ≤ log α + log (m + 1) := by
    rw [← log_mul hα₀.ne' (by positivity : m + 1 ≠ 0)]
    exact log_le_log (by positivity) (by nlinarith)
  have hmul := mul_nonneg hK hg₁
  have hdiv := div_le_div_of_nonneg_right (mean_mem_Icc hX t).2 hm.le
  rw [hf₀, hg₀] at hi₀
  simp only [sub_zero, mul_sub, mul_one] at hi₀
  dsimp only [F, G] at hf₁ hmul
  linarith only [hi₀, hf₁, heq, hlog, hmul, hdiv]

open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
  (sum_inv_mul_succ ae_exists_hit_of_bound)

private noncomputable def fixationObservable (n : ℕ) (x : ℝ) : ℝ :=
  x + ∑ k ∈ Finset.range n, x ^ (k + 2) / (((k : ℝ) + 1) * (k + 2))

private theorem contDiff_fixationObservable (n : ℕ) : ContDiff ℝ 2 (fixationObservable n) := by
  unfold fixationObservable
  fun_prop

private theorem fixationObservable_mem (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fixationObservable n x ∈ Icc 0 2 := by
  unfold fixationObservable
  have hx₀ := hx.1
  refine ⟨add_nonneg hx.1 (Finset.sum_nonneg (fun k _ => by positivity)), ?_⟩
  have h := Finset.sum_le_sum (s := Finset.range n) (fun k _ =>
    div_le_div_of_nonneg_right (pow_le_one₀ (n := k + 2) hx.1 hx.2)
      (show 0 ≤ ((k : ℝ) + 1) * (k + 2) by positivity))
  rw [sum_inv_mul_succ] at h
  linarith [hx.2, show (0 : ℝ) ≤ 1 / (n + 1) by positivity]

private theorem fixation_generator_lower {b : ℝ → ℝ} (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hb : 0 ≤ b x) :
    b x + x * (1 - x ^ n) / 2 ≤
      diffusionGenerator b (fun x => x * (1 - x)) (fixationObservable n) x := by
  let D := fun y : ℝ => 1 + ∑ k ∈ Finset.range n, y ^ (k + 1) / ((k : ℝ) + 1)
  have h₁ (y : ℝ) : HasDerivAt (fixationObservable n) (D y) y := by
    unfold fixationObservable D
    refine (hasDerivAt_id' y).add (HasDerivAt.fun_sum fun k _ => ?_)
    convert (hasDerivAt_pow (k + 2) y).div_const (((k : ℝ) + 1) * (k + 2)) using 1
    simp only [show k + 2 - 1 = k + 1 by omega, Nat.cast_add, Nat.cast_ofNat]
    field_simp
  have h₂ : HasDerivAt (deriv (fixationObservable n)) (∑ k ∈ Finset.range n, x ^ k) x := by
    rw [show deriv (fixationObservable n) = D from funext fun y => (h₁ y).deriv]
    unfold D
    refine HasDerivAt.const_add 1 (HasDerivAt.fun_sum fun k _ => ?_)
    convert (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_succ]
    field_simp
  unfold diffusionGenerator
  rw [(h₁ x).deriv, h₂.deriv]
  have hs := geom_sum_mul_neg x n
  have hx₀ := hx.1
  have hd : 1 ≤ D x := le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => by positivity))
  nlinarith only [congrArg (fun r : ℝ => x * r) hs, mul_le_mul_of_nonneg_left hd hb]

private theorem ae_hits_one [IsProbabilityMeasure μ] {α h : ℝ} (hα : 0 < α)
    (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∃ t, X t ω = 1 := by
  let Y := fun (t : ℝ≥0) (ω : Ω) => (X t ω + 1) / 2
  have hclamp (t : ℝ≥0) (ω : Ω) :
      max 0 (min 1 (2 * Y t ω - 1)) = X t ω := by
    have he : 2 * Y t ω - 1 = X t ω := by dsimp [Y]; ring
    rw [he, clamp_eq (hX.1 t ω)]
  let g := fun n y => sweepGenerator α h (fixationObservable n) (max 0 (min 1 (2 * y - 1)))
  have hb := continuousOn_conditionedDrift α h
  have hgg (n : ℕ) : Continuous (g n) :=
    (continuous_clamp _ (continuousOn_generator hb (contDiff_fixationObservable n))).comp
      (by fun_prop)
  have hε : 0 < min (1 / 8 : ℝ) (exp (-α) / 2) := lt_min (by norm_num) (by positivity)
  have ha := ae_exists_hit_of_bound (X := Y) (μ := μ)
    (fun ω => ((hX.2.1 ω).add_const 1).div_const 2)
    (fun t ω => ⟨by dsimp [Y]; linarith [(hX.1 t ω).1],
      by dsimp [Y]; linarith [(hX.1 t ω).2]⟩) g hgg ?_ hε ?_ (C := 2) ?_ ?_
  · filter_upwards [ha] with ω ⟨t, ht⟩
    have hnn := (hX.1 t ω).1
    use t
    dsimp [Y] at ht
    rcases ht with h | h <;> linarith
  · intro n y _
    let x := max 0 (min 1 (2 * y - 1))
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hb₀ := conditionedDrift_nonneg hα hh hx
    exact (add_nonneg hb₀
      (div_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))) (by norm_num))).trans
      (fixation_generator_lower n hx hb₀)
  · intro a ha
    have haz : 0 < a := ha.1
    have ha₁ : a < 1 := ha.2.trans (by norm_num)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 ha₁.le)
      (show 1 - a < 1 by linarith)
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
    refine ⟨n, fun y hy => ?_⟩
    let x := max 0 (min 1 (2 * y - 1))
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hxa : x ≤ 1 - a := by
      apply max_le (sub_nonneg.2 ha₁.le)
      exact (min_le_right _ _).trans (by linarith [hy.2])
    have hpow := (pow_le_pow_left₀ hx.1 hxa n).trans hn.le
    have hb₀ := conditionedDrift_nonneg hα hh hx
    have hL := fixation_generator_lower n hx hb₀
    change _ ≤ sweepGenerator α h (fixationObservable n) x
    rcases le_total x (1 / 2) with h | h
    · apply (min_le_right _ _).trans
      have hs : 0 ≤ sweepDrift α _ x :=
        (mul_nonneg (mul_nonneg hα.le (le_min hh.1.le (sub_nonneg.2 hh.2.le)))
          (mul_nonneg hx.1 (sub_nonneg.2 hx.2))).trans (sweepDrift_lower hα hh hx)
      have he : exp (-α) ≤ exp (-2 * α * x) := exp_le_exp.2 (by nlinarith)
      have hd := (drift_bounds hα hh hx).1
      nlinarith [mul_le_mul he (show 1 / 2 ≤ 1 - x by linarith)
        (by norm_num) (exp_pos (-2 * α * x)).le, mul_nonneg hx.1 (sub_nonneg.2
        (pow_le_one₀ (n := n) hx.1 hx.2))]
    · apply (min_le_left _ _).trans
      nlinarith [mul_le_mul h (show 1 / 2 ≤ 1 - x ^ n by linarith) (by norm_num) hx.1]
  · intro n t
    simp only [g, hclamp]
    have hf := contDiff_fixationObservable n
    have hM := hX.2.2.2 _ hf
    have h₁ := integrable_observable hX hf.continuous.continuousOn (t : ℝ)
    have h₀ := integrable_observable hX hf.continuous.continuousOn 0
    have hi := (h₁.sub (by simpa only [Real.toNNReal_zero] using h₀)).sub (hM.integrable t)
    refine hi.congr (ae_of_all _ fun ω => ?_)
    simp only [Pi.sub_apply, Real.toNNReal_coe, sweepGenerator]
    ring
  · intro n t
    simp only [g, hclamp]
    have hf := contDiff_fixationObservable n
    have he := integral_mean_swap hX (g := sweepGenerator α h (fixationObservable n))
      (continuousOn_generator hb hf) (show (0 : ℝ) ≤ (t : ℝ) from t.2)
    rw [he]
    change (∫ r in (0 : ℝ)..(t : ℝ), meanObservable μ X
      (diffusionGenerator (conditionedSweepDrift α h) (fun x => x * (1 - x))
        (fixationObservable n)) r) ≤ 2
    rw [dynkin hX hb hf (show (0 : ℝ) ≤ (t : ℝ) from t.2)]
    have h₀ : 0 ≤ meanObservable μ X (fixationObservable n) 0 :=
      integral_nonneg (fun ω => (fixationObservable_mem n (hX.1 _ ω)).1)
    have h₁ : meanObservable μ X (fixationObservable n) t ≤ 2 := by
      calc
        _ ≤ ∫ _ : Ω, (2 : ℝ) ∂μ := integral_mono
          (integrable_observable hX hf.continuous.continuousOn _) (integrable_const _)
          (fun ω => (fixationObservable_mem n (hX.1 _ ω)).2)
        _ = 2 := by simp
    linarith

open Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival
  (isStoppingTime_hittingAfter_of_isClosed apply_hittingAfter
    setIntegral_stoppedValue_eq integrable_stoppedValue)

private theorem ae_fixed_after_fixation [IsProbabilityMeasure μ] {α h : ℝ}
    (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    ∀ᵐ ω ∂μ, ∀ t ≥ fixationTime X ω, X t ω = 1 := by
  let τ := hittingAfter X ({1} : Set ℝ) 0
  have hτ : IsStoppingTime ℱ τ :=
    isStoppingTime_hittingAfter_of_isClosed hX.2.2.1.adapted hX.2.1 isClosed_singleton 0
  let A (s : ℝ≥0) (ω : Ω) := ∫ r in (0 : ℝ)..(s : ℝ),
    conditionedSweepDrift α h (X (Real.toNNReal r) ω)
  have hcont (ω : Ω) : Continuous fun r : ℝ =>
      conditionedSweepDrift α h (X (Real.toNNReal r) ω) :=
    (continuousOn_conditionedDrift α h).comp_continuous
      ((hX.2.1 ω).comp continuous_real_toNNReal) (fun _ => hX.1 _ _)
  let M (s : ℝ≥0) (ω : Ω) := X s ω - X 0 ω - A s ω
  have hM : Martingale M ℱ μ := by
    have h := hX.2.2.2 id contDiff_id
    rw [generator_id] at h
    exact h
  have hMc (ω : Ω) : Continuous fun t => M t ω := by
    have hA : Continuous fun t : ℝ => ∫ r in (0 : ℝ)..t,
        conditionedSweepDrift α h (X (Real.toNNReal r) ω) :=
      continuous_iff_continuousAt.mpr fun t =>
        ((hcont ω).integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
    exact ((hX.2.1 ω).sub continuous_const).sub (hA.comp NNReal.continuous_coe)
  have htime (t : ℝ≥0) : ∀ᵐ ω ∂μ, τ ω ≤ t → X t ω = 1 := by
    let σ := fun ω => min (τ ω) (t : WithTop ℝ≥0)
    have hσt (ω : Ω) : σ ω ≤ t := min_le_right _ _
    have hσ := hτ.min_const t
    have hσexpect := setIntegral_stoppedValue_eq hM hMc hσ (s := 0) (n := t) zero_le
      hσt MeasurableSet.univ (fun _ _ => by simp)
    have htexpect := hM.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
    have hz : (∫ ω, stoppedValue M σ ω - M t ω ∂μ) = 0 := by
      rw [integral_sub (integrable_stoppedValue hM hMc hσ hσt) (hM.integrable t)]
      simpa only [setIntegral_univ, htexpect, sub_self] using
        sub_eq_zero.mpr hσexpect
    have hA (ω : Ω) : A (σ ω).untopA ω ≤ A t ω := by
      have hs := WithTop.untopA_le (hσt ω)
      have hst : ((σ ω).untopA : ℝ) ≤ t := by exact_mod_cast hs
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcont ω).intervalIntegrable 0 ((σ ω).untopA : ℝ))
        ((hcont ω).intervalIntegrable ((σ ω).untopA : ℝ) t)
      have hn := intervalIntegral.integral_nonneg (μ := volume) hst fun r _ =>
        conditionedDrift_nonneg hα hh (hX.1 (Real.toNNReal r) ω)
      dsimp only [A]
      linarith only [h, hn]
    have hXle (ω : Ω) : X t ω ≤ X (σ ω).untopA ω := by
      by_cases hle : τ ω ≤ t
      · have hfin := (hle.trans_lt (WithTop.coe_lt_top t)).ne
        have hhit := apply_hittingAfter (hX.2.1 ω) (y := 1) hfin
        have heq : σ ω = τ ω := min_eq_left hle
        rw [heq]
        exact (hX.1 t ω).2.trans_eq hhit.symm
      · have he : σ ω = (t : WithTop ℝ≥0) := min_eq_right (le_of_not_ge hle)
        rw [he, WithTop.untopA, WithTop.untopD_coe]
    have hnn : 0 ≤ᵐ[μ] (fun ω => stoppedValue M σ ω - M t ω) := ae_of_all _ fun ω => by
      simp only [stoppedValue, M, Pi.zero_apply]
      linarith only [hA ω, hXle ω]
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_stoppedValue hM hMc hσ hσt).sub (hM.integrable t))).1 hz
    filter_upwards [hzero] with ω he hle
    have hfin := (hle.trans_lt (WithTop.coe_lt_top t)).ne
    have hhit := apply_hittingAfter (hX.2.1 ω) (y := 1) hfin
    have h := hA ω
    have heq : σ ω = τ ω := min_eq_left hle
    rw [heq] at h
    simp only [stoppedValue, M, heq, Pi.zero_apply] at he
    change X (τ ω).untopA ω = 1 at hhit
    linarith only [hhit, he, h, (hX.1 t ω).2]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  filter_upwards [ae_all_iff.2 (fun k => htime (u k)), ae_hits_one hα hh hX] with ω hU hhit
  have hτeq : τ ω = (fixationTime X ω : WithTop ℝ≥0) := by
    classical
    simp only [τ, hittingAfter, zero_le, Set.mem_singleton_iff, true_and,
      hhit, ↓reduceIte, fixationTime]
  have hfix : X (fixationTime X ω) ω = 1 := by
    have hfin : τ ω ≠ ⊤ := hτeq.trans_ne WithTop.coe_ne_top
    have h := apply_hittingAfter (hX.2.1 ω) (y := 1) hfin
    change X (τ ω).untopA ω = 1 at h
    simpa only [hτeq, WithTop.untopA, WithTop.untopD_coe] using h
  intro t hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact hfix
  · by_contra hne
    obtain ⟨k, hk⟩ := hu.exists_mem_open
      ((isOpen_ne_fun (hX.2.1 ω) continuous_const).inter isOpen_Ioi)
      (show ({r | X r ω ≠ 1} ∩ Ioi (fixationTime X ω)).Nonempty from ⟨t, hne, hlt⟩)
    exact hk.1 (hU k (hτeq.trans_le (WithTop.coe_le_coe.mpr hk.2.le)))

private theorem integrable_exp_on_Ioi :
    IntegrableOn (fun u : ℝ => exp (-u)) (Ioi 0) := by
  simpa only [neg_one_mul] using
    (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)

-- After fixation the path has frequency one, so its discounted tail contributes the
-- initial exponential term in the lineage formula.
private theorem lineage_eq_discounted_path {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 ≤ T)
    {x : ℝ → ℝ} (hx : Continuous x) (hxI : ∀ t, x t ∈ Icc (0 : ℝ) 1)
    (hfix : ∀ t ≥ T, x t = 1) :
    lineageBeneficialProb ρ T x T = ∫ u in Ioi (0 : ℝ), exp (-u) * x (u / ρ) := by
  let q := fun u : ℝ => exp (-u) * x (u / ρ)
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hi : IntegrableOn q (Ioi 0) := integrable_exp_on_Ioi.mono'
    hq.aestronglyMeasurable (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hxI _).1)]
      exact mul_le_of_le_one_right (exp_pos _).le (hxI _).2)
  have hρT := mul_nonneg hρ.le hT
  have hsplit : (∫ u in Ioi (0 : ℝ), q u) =
      (∫ u in 0..ρ * T, q u) + (∫ u in Ioi (ρ * T), exp (-u)) := by
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hρT]
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hρT)),
      ← intervalIntegral.integral_of_le hρT]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [q, hfix (u / ρ) ((le_div_iff₀ hρ).2 (by
      simpa only [mul_comm] using (mem_Ioi.mp hu).le)), mul_one]
  have hscale : (∫ u in 0..ρ * T, q u) =
      ρ * ∫ t in (0 : ℝ)..T, exp (-(ρ * t)) * x t := by
    have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := T) q ρ
    simpa only [smul_eq_mul, mul_zero, q, mul_div_cancel_left₀ _ hρ.ne'] using h.symm
  have hreverse : (∫ r in (0 : ℝ)..T, exp (ρ * r) * x (T - r)) =
      ∫ t in (0 : ℝ)..T, exp (ρ * (T - t)) * x t := by
    let f := fun t : ℝ => exp (ρ * (T - t)) * x t
    have he : (fun r => exp (ρ * r) * x (T - r)) = fun r => f (T - r) := by
      ext r
      simp [f]
    rw [he, intervalIntegral.integral_comp_sub_left f T, sub_self, sub_zero]
  have hfactor : (∫ t in (0 : ℝ)..T, exp (ρ * (T - t)) * x t) =
      exp (ρ * T) * ∫ t in (0 : ℝ)..T, exp (-(ρ * t)) * x t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring
  change lineageBeneficialProb ρ T x T = ∫ u in Ioi (0 : ℝ), q u
  rw [lineageBeneficialProb, hsplit, hscale, hreverse, hfactor, integral_exp_neg_Ioi]
  have he : exp (-(ρ * T)) * exp (ρ * T) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination (ρ * ∫ t in (0 : ℝ)..T, exp (-(ρ * t)) * x t) * he

private theorem mean_lineage_eq_discounted [IsProbabilityMeasure μ] {α h ρ : ℝ}
    (hα : 0 < α) (hh : h ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α h) ℱ μ X) :
    (∫ ω, lineageBeneficialProb ρ (fixationTime X ω)
        (fun t => X (Real.toNNReal t) ω) (fixationTime X ω) ∂μ) =
      ∫ u in Ioi (0 : ℝ), exp (-u) * meanObservable μ X id (u / ρ) := by
  let f := fun u (ω : Ω) => exp (-u) * X (Real.toNNReal (u / ρ)) ω
  have hQ : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod μ) := by
    have hm : Measurable (Function.uncurry f) :=
      (continuous_exp.comp continuous_neg).measurable.comp measurable_fst |>.mul
        ((measurable_path hX).comp ((measurable_fst.div_const ρ).prodMk measurable_snd))
    have hi : Integrable (fun q : ℝ × Ω => exp (-q.1))
        ((volume.restrict (Ioi 0)).prod μ) := integrable_exp_on_Ioi.integrable.comp_fst μ
    refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hx := hX.1 (Real.toNNReal (q.1 / ρ)) q.2
    simp only [Function.uncurry, f, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (exp_pos _).le hx.1)]
    exact mul_le_of_le_one_right (exp_pos _).le hx.2
  calc
    _ = ∫ ω, (∫ u in Ioi (0 : ℝ), f u ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_fixed_after_fixation hα hh hX] with ω hω
      exact lineage_eq_discounted_path hρ (fixationTime X ω).2
        ((hX.2.1 ω).comp continuous_real_toNNReal) (fun _ => hX.1 _ _)
        (fun t ht => hω _ (NNReal.le_toNNReal_of_coe_le ht))
    _ = ∫ u in Ioi (0 : ℝ), ∫ ω, f u ω ∂μ :=
      (integral_integral_swap hQ).symm
    _ = _ := by simp only [f, integral_const_mul, meanObservable, id_eq]

end Expectations

section Limit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : ℝ → Filtration ℝ≥0 mΩ}
  {μ : ℝ → Measure Ω} {X : ℝ → ℝ≥0 → Ω → ℝ} {h : ℝ}

private noncomputable def sweepScaleTime (α : ℝ) : ℝ := log α / α

private theorem sweepScaleTime_pos {α : ℝ} (hα : 1 < α) : 0 < sweepScaleTime α :=
  div_pos (log_pos hα) (zero_lt_one.trans hα)

private theorem mean_before_transition
    (hh : h ∈ Ioo (0 : ℝ) 1) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α))
    (hX₀ : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0)
    {t : ℝ → ℝ} (ht₀ : ∀ᶠ α in atTop, 0 ≤ t α) {v : ℝ}
    (ht : Tendsto (fun α => t α / sweepScaleTime α) atTop (𝓝 v)) (hv : v < 1 / h) :
    Tendsto (fun α => meanObservable (μ α) (X α) id (t α)) atTop (𝓝 0) := by
  obtain ⟨a, hva, hah⟩ := exists_between hv
  have hah' : a * h < 1 := (lt_div_iff₀ hh.1).1 hah
  have hlim : Tendsto (fun α : ℝ => (exp (2 / h) / h) * α ^ (a * h - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub, mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hah')).const_mul (exp (2 / h) / h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (mean_mem_Icc (hX _ (zero_lt_one.trans hα)) _).1
  · filter_upwards [eventually_gt_atTop (1 : ℝ), ht₀, ht.eventually_lt_const hva] with α hα htα hta
    have hα₀ := zero_lt_one.trans hα
    have hs := (div_lt_iff₀ (sweepScaleTime_pos hα)).1 hta
    have hi : α * h * t α ≤ log α * (a * h) := by
      have hs' := mul_le_mul_of_nonneg_left hs.le (mul_nonneg hα₀.le hh.1.le)
      have he : α * h * (a * sweepScaleTime α) = log α * (a * h) := by
        unfold sweepScaleTime
        field_simp [hα₀.ne']
      exact hs'.trans_eq he
    calc
      _ ≤ exp (2 / h) / (α * h) * exp (α * h * t α) :=
        mean_early_bound hα₀ hh (hX α hα₀) (hX₀ α hα₀) htα
      _ ≤ exp (2 / h) / (α * h) * exp (log α * (a * h)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr hi)
          (div_nonneg (exp_pos _).le (mul_nonneg hα₀.le hh.1.le))
      _ = _ := by
        rw [rpow_def_of_pos hα₀, mul_sub, mul_one, exp_sub, exp_log hα₀]
        ring

private theorem mean_after_transition
    (hh : h ∈ Ioo (0 : ℝ) 1) (hμ : ∀ α, IsProbabilityMeasure (μ α))
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α))
    (hX₀ : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0)
    {t : ℝ → ℝ} {v : ℝ}
    (ht : Tendsto (fun α => t α / sweepScaleTime α) atTop (𝓝 v)) (hv : 1 / h < v) :
    Tendsto (fun α => meanObservable (μ α) (X α) id (t α)) atTop (𝓝 1) := by
  let M := fun α => meanObservable (μ α) (X α) id
  obtain ⟨C, hC⟩ := mean_occupation_bound (mΩ := mΩ) hh
  have hC₀ : Tendsto (fun α => C / (h * log α)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.const_mul_atTop hh.1)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro y hy
    have he₀ : 0 < (1 - y) * (v - 1 / h) := mul_pos (sub_pos.2 hy) (sub_pos.2 hv)
    have hz : 0 < 1 / h := one_div_pos.2 hh.1
    obtain ⟨a, ha, hah⟩ := exists_between
      (max_lt hz (by linarith : 1 / h - (1 - y) * (v - 1 / h) < 1 / h))
    have ha₀ : 0 < a := (le_max_left _ _).trans_lt ha
    have hav : a < v := hah.trans hv
    let s := fun α => a * sweepScaleTime α
    have hs₀ : ∀ᶠ α in atTop, 0 ≤ s α := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      exact mul_nonneg ha₀.le (sweepScaleTime_pos hα).le
    have hs : Tendsto (fun α => s α / sweepScaleTime α) atTop (𝓝 a) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      dsimp [s]
      rw [mul_div_cancel_right₀ _ (sweepScaleTime_pos hα).ne']
    have hMs := mean_before_transition hh hμ hX hX₀ hs₀ hs hah
    let R := fun α => 1 / h + C / (h * log α) - a * (1 - M α (s α))
    let Q := fun α => (t α / sweepScaleTime α - a) * (1 - y)
    have hR : Tendsto R atTop (𝓝 (1 / h - a)) := by
      simpa only [R, add_zero, sub_zero, mul_one] using
        ((tendsto_const_nhds (x := 1 / h)).add hC₀).sub
          (((tendsto_const_nhds (x := (1 : ℝ))).sub hMs).const_mul a)
    have hQ : Tendsto Q atTop (𝓝 ((v - a) * (1 - y))) :=
      (ht.sub_const a).mul_const (1 - y)
    have hRQ : 1 / h - a < (v - a) * (1 - y) := by
      have hlt := (le_max_right (0 : ℝ) _).trans_lt ha
      have hnn := mul_pos (sub_pos.2 hah) (sub_pos.2 hy)
      nlinarith only [hlt, hnn]
    filter_upwards [eventually_gt_atTop (1 : ℝ), hs₀, ht.eventually_const_lt hav,
      hR.eventually_lt hQ hRQ] with α hα hsα hst hRQα
    have hα₀ := zero_lt_one.trans hα
    have hA := sweepScaleTime_pos hα
    have hst' : s α ≤ t α := ((lt_div_iff₀ hA).1 hst).le
    have htα : 0 ≤ t α := hsα.trans hst'
    have hmono := mean_mono (hX α hα₀) (continuousOn_conditionedDrift α h)
      (fun x => conditionedDrift_nonneg hα₀ hh)
    have hm : Continuous (M α) := continuous_mean (hX α hα₀) continuous_id.continuousOn
    have hd : Continuous (fun r => 1 - M α r) := continuous_const.sub hm
    have h₁ := intervalIntegral.integral_mono_on (μ := volume) hsα
      (intervalIntegrable_const (c := 1 - M α (s α))) (hd.intervalIntegrable 0 (s α))
      (fun r hr => sub_le_sub_left (hmono hr.1 hsα hr.2) 1)
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) hst'
      (intervalIntegrable_const (c := 1 - M α (t α))) (hd.intervalIntegrable (s α) (t α))
      (fun r hr => sub_le_sub_left (hmono (hsα.trans hr.1) htα hr.2) 1)
    have hsum := add_le_add h₁ h₂
    rw [intervalIntegral.integral_add_adjacent_intervals (hd.intervalIntegrable 0 (s α))
      (hd.intervalIntegrable (s α) (t α))] at hsum
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hsum
    have hsum' := (mul_le_mul_of_nonneg_left hsum (mul_nonneg hα₀.le hh.1.le)).trans
      (hC hα.le (hX α hα₀) (hX₀ α hα₀) htα)
    have heq : ((log α + C) / (h * log α)) = 1 / h + C / (h * log α) := by
      field_simp [hh.1.ne', (log_pos hα).ne']
    have hfactor : (t α / sweepScaleTime α - a) * (1 - M α (t α)) ≤ R α := by
      dsimp [R]
      have he : (a * (1 - M α (s α)) +
          (t α / sweepScaleTime α - a) * (1 - M α (t α))) * (h * log α) =
          α * h * (s α * (1 - M α (s α)) +
            (t α - s α) * (1 - M α (t α))) := by
        dsimp [s, sweepScaleTime]
        field_simp [hα₀.ne', (log_pos hα).ne']
      have hfinal := (le_div_iff₀ (mul_pos hh.1 (log_pos hα))).2 (he.trans_le hsum')
      rw [heq] at hfinal
      linarith only [hfinal]
    change y < M α (t α)
    have hlt := hfactor.trans_lt hRQα
    dsimp [Q] at hlt
    have h := lt_of_mul_lt_mul_left hlt (sub_nonneg.2 hst.le)
    linarith only [h]
  · intro y hy
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (mean_mem_Icc (hX _ (zero_lt_one.trans hα)) _).2.trans_lt hy

end Limit

end Helpers

/-- **A single lineage in an incompletely dominant sweep.** Let `0 < h < 1`, `κ > 0` and let
the recombination rates `ρ_α` satisfy `ρ_α log α / α → κ` as `α → ∞`. For every sample space
`Ω` and every family of filtrations `ℱ_α`, probability measures `μ_α` and processes `X_α` such
that, for every `α > 0`, `X_α` solves the martingale problem for `conditionedSweepDrift α h`
with `X_α 0 = 0` almost surely, write `T*_α = fixationTime X_α`. The probability that a lineage
sampled in the beneficial background at the end of the sweep is there at its start, the mean
over `μ_α` of `lineageBeneficialProb ρ_α T*_α X_α T*_α`, tends to `exp (-κ / h)`.

Source: G. Ewing, J. Hermisson, P. Pfaffelhuber and J. Rudolf, *Selective sweeps for recessive
alleles and for other modes of dominance*, J. Math. Biol. 63 (2011) 399–431, arXiv:1005.5536,
Theorem 4, equation (4.5). -/
public theorem lineageBeneficialProb_incomplete (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) (κ : ℝ)
    (hκ : 0 < κ) (ρ : ℝ → ℝ) (hρ : Tendsto (fun α => ρ α * log α / α) atTop (𝓝 κ))
    (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    Tendsto (fun α => ∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) atTop
      (𝓝 (exp (-(κ / h))))
    := by
  have hρpos : ∀ᶠ α in atTop, 0 < ρ α := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hρ.eventually_const_lt hκ] with α hα hr
    have hp : 0 < ρ α * sweepScaleTime α := by
      simpa only [sweepScaleTime, mul_div_assoc] using hr
    by_contra! h
    exact hp.not_ge (mul_nonpos_of_nonpos_of_nonneg h (sweepScaleTime_pos hα).le)
  let F := fun α u => exp (-u) * meanObservable (μ α) (X α) id (u / ρ α)
  let G := (Ioi (κ / h)).indicator (fun u : ℝ => exp (-u))
  have hG : (∫ u in Ioi (0 : ℝ), G u) = exp (-(κ / h)) := by
    dsimp only [G]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi (div_nonneg hκ.le hh.1.le)), integral_exp_neg_Ioi]
  have hav : ∀ᵐ u : ℝ ∂volume, u ≠ κ / h := by
    rw [ae_iff]
    simp
  have hlim : Tendsto (fun α => ∫ u in Ioi (0 : ℝ), F α u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), G u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => exp (-u))
      ?_ ?_ integrable_exp_on_Ioi ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      have hc := continuous_mean (hX α hα) continuous_id.continuousOn
      exact (continuous_neg.rexp.mul (hc.comp (continuous_id.div_const (ρ α)))).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      exact ae_of_all _ fun u => by
        have hm := mean_mem_Icc (hX α hα) (u / ρ α)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hm.1)]
        exact mul_le_of_le_one_right (exp_pos _).le hm.2
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, ae_restrict_of_ae hav]
        with u hu hune
      have ht : Tendsto (fun α => (u / ρ α) / sweepScaleTime α) atTop (𝓝 (u / κ)) := by
        refine ((tendsto_const_nhds (x := u)).div hρ hκ.ne').congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ), hρpos] with α hα hr
        dsimp [sweepScaleTime]
        field_simp [hr.ne', (zero_lt_one.trans hα).ne', (log_pos hα).ne']
      rcases lt_or_gt_of_ne hune with hlt | hgt
      · have hv : u / κ < 1 / h := by
          apply (div_lt_iff₀ hκ).2
          convert hlt using 1
          ring
        have ht₀ : ∀ᶠ α in atTop, 0 ≤ u / ρ α :=
          hρpos.mono fun _ hρ => div_nonneg (mem_Ioi.mp hu).le hρ.le
        have hm := mean_before_transition hh hμ hX hX0 ht₀ ht hv
        have hu' : u ∉ Ioi (κ / h) := not_lt.mpr hlt.le
        simpa only [F, G, indicator_of_notMem hu', mul_zero] using hm.const_mul (exp (-u))
      · have hv : 1 / h < u / κ := by
          apply (lt_div_iff₀ hκ).2
          convert hgt using 1
          ring
        have hm := mean_after_transition hh hμ hX hX0 ht hv
        simpa only [F, G, indicator_of_mem (mem_Ioi.mpr hgt), mul_one] using
          hm.const_mul (exp (-u))
  rw [hG] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hρpos] with α hα hr
  exact (mean_lineage_eq_discounted hα hh hr (hX α hα)).symm

end WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted
