/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Numerical.ValidationConfidenceInterval
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.Resampling.BootstrapQuantile
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic coverage of the Student validation interval

## i. Overview

Apply the strong law to observations and their squares for consistency of the canonical sample
scale. On an auxiliary i.i.d. standard-normal sample, the exact Student pivot law and scale
consistency give convergence of the actual critical points. For general observations the CLT
and Slutsky give a limit for the width minus the absolute centered mean. This final comparison
never divides by the sample scale and includes tied samples.

## ii. Key result

`validationInterval_coverage_tendsto` gives limiting coverage `1 - α` for i.i.d. measurements
with finite, positive variance, using the original validation interval and varying Student
critical points.

## iii. References

* W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and
  Experiment: Validation Metrics*, SAND2005-4302, §4.1.1–4.1.2, for the validation interval.
  The asymptotic coverage proof is supplied here using the in-repository probability results.
-/

@[expose] public section

namespace PhyslibExt.ValidationConfidenceInterval

open Filter Finset MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.FiniteProbability
  (sampleMean sampleVarUnbiased sampleVarUnbiased_eq_sum_div sum_sq_sub_sampleMean)
open MathlibExt.Probability.ContinuousDistributions
  (sampleMean_fin_eq_sum_range_div sampleStdDev studentTPivot StudentTPivotLaw ae_tendsto_sampleMean)
open scoped Topology BigOperators NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The centered numerator of the Student statistic, with the population mean subtracted. -/
private noncomputable def centered (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (sampleMean (fun i : Fin n => X i ω) - (∫ z, X 0 z ∂P))

private theorem sampleStdDev_aemeasurable (X : ℕ → Ω → ℝ) (hX : ∀ i, AEMeasurable (X i) P)
    (n : ℕ) : AEMeasurable (sampleStdDev X n) P := by
  have hm : AEMeasurable (fun ω => sampleMean (fun i : Fin n => X i ω)) P := by
    simp only [sampleMean_fin_eq_sum_range_div]
    exact (Finset.aemeasurable_fun_sum (range n) fun i _ => hX i).div_const _
  have hpow : Measurable (fun z : ℝ => z ^ 2) := by fun_prop
  have hs := Finset.aemeasurable_fun_sum (univ : Finset (Fin n))
    (fun i _ => hpow.comp_aemeasurable ((hX i).sub hm))
  have hv : AEMeasurable (fun ω => sampleVarUnbiased (fun i : Fin n => X i ω)) P := by
    simpa only [sampleVarUnbiased_eq_sum_div, Fintype.card_fin] using hs.div_const ((n : ℝ) - 1)
  exact Real.continuous_sqrt.measurable.comp_aemeasurable hv

private theorem sample_ratio_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right _ (-1 : ℝ) hn)
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have h : Tendsto (fun n : ℕ => 1 + ((n : ℝ) - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hi
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hd] <;> ring

private theorem varianceAt_formula (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    sampleVarUnbiased (fun i : Fin n => X i ω) = (n : ℝ) / ((n : ℝ) - 1) *
      (sampleMean (fun i : Fin n => (X i ω) ^ 2) - (sampleMean (fun i : Fin n => X i ω)) ^ 2) := by
  rw [sampleVarUnbiased_eq_sum_div, sum_sq_sub_sampleMean, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (X i ω) ^ 2) n,
    sampleMean_fin_eq_sum_range_div (fun i z => (X i z) ^ 2) n ω]
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hn0, hn1] <;> ring

private theorem sampleStdDev_ae_tendsto (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hSq : MemLp (X 0) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleStdDev X n ω) atTop (𝓝 (√(variance (X 0) P))) := by
  have hmean := ae_tendsto_sampleMean (X := X) (hSq.integrable one_le_two)
    (fun i j hij => hIndep.indepFun hij) hIdent
  have hpow : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have hind : iIndepFun (fun i ω => (X i ω) ^ 2) P := hIndep.comp (fun _ x => x ^ 2) fun _ => hpow
  have hsecond := ae_tendsto_sampleMean (X := fun i ω => (X i ω) ^ 2) hSq.integrable_sq
    (fun i j hij => hind.indepFun hij) (fun i => (hIdent i).comp hpow)
  filter_upwards [hmean, hsecond] with ω hm hs
  have hvar := variance_eq_sub hSq
  simp only [Pi.pow_apply] at hvar
  have hraw : Tendsto (fun n : ℕ =>
      sampleMean (fun i : Fin n => (X i ω) ^ 2) - (sampleMean (fun i : Fin n => X i ω)) ^ 2)
      atTop (𝓝 (variance (X 0) P)) := by
    rw [hvar]
    exact hs.sub (hm.pow 2)
  have hproduct := sample_ratio_tendsto.mul hraw
  rw [one_mul] at hproduct
  have hvar' : Tendsto (fun n => sampleVarUnbiased (fun i : Fin n => X i ω))
      atTop (𝓝 (variance (X 0) P)) := by
    refine hproduct.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact (varianceAt_formula X hn ω).symm
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hvar'

private theorem centered_clt (X : ℕ → Ω → ℝ) (hIndep : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hSq : MemLp (X 0) 2 P) :
    TendstoInDistribution (centered P X) atTop (id : ℝ → ℝ) (fun _ => P)
      (gaussianReal 0 (variance (X 0) P).toNNReal) := by
  have hGaussian : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (variance (X 0) P).toNNReal)
      (gaussianReal 0 (variance (X 0) P).toNNReal) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hGaussian hSq hIndep hIdent
  have heq (n : ℕ) (ω : Ω) :
      (√(n : ℝ))⁻¹ * ((∑ i ∈ range n, X i ω) - n * (∫ z, X 0 z ∂P)) = centered P X n ω := by
    rw [centered, sampleMean_fin_eq_sum_range_div]
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hs := Real.sq_sqrt hn'.le
      field_simp [hn'.ne', (Real.sqrt_pos.mpr hn').ne']
      nlinarith [congrArg (fun x : ℝ => x * (∑ i ∈ range n, X i ω)) hs,
        congrArg (fun x : ℝ => x * ((n : ℝ) * ∫ z, X 0 z ∂P)) hs]
  exact h.congr (fun n => ae_of_all _ (heq n)) (ae_of_all _ fun _ => rfl)

-- On an auxiliary standard Gaussian sequence the same studentized statistic has the exact
-- Student law at every n ≥ 2. Its denominator tends to one, so its quantiles tend to normal ones.
private theorem student_critical_tendsto {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => cdfQuantile (studentTMeasure (n - 1)) q) atTop
      (𝓝 (cdfQuantile (gaussianReal 0 1) q)) := by
  let G := gaussianReal 0 1
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => G)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let X (i : ℕ) (ω : ℕ → ℝ) : ℝ := ω i
  have hmp (i : ℕ) : MeasurePreserving (X i) μ G :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => G) i
  have hx (i : ℕ) : Measurable (X i) := (hmp i).measurable
  have hlaw (i : ℕ) : HasLaw (X i) G μ := ⟨(hx i).aemeasurable, (hmp i).map_eq⟩
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) μ μ :=
    ⟨(hx i).aemeasurable, (hx 0).aemeasurable, (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩
  have hind : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ : ℕ => id) fun _ => measurable_id
  have hSq : MemLp (X 0) 2 μ := (memLp_id_gaussianReal 2).comp_measurePreserving (hmp 0)
  have hv : variance (X 0) μ = 1 := by
    have h := (hlaw 0).variance_eq.trans variance_id_gaussianReal
    simpa [G] using h
  have hmean : (∫ z, X 0 z ∂μ) = 0 :=
    (hlaw 0).integral_eq.trans integral_id_gaussianReal
  have hZ : TendstoInDistribution (centered μ X) atTop (id : ℝ → ℝ)
      (fun _ => μ) G := by
    simpa [hv, G] using centered_clt X hind hid hSq
  have hsdm (n : ℕ) : AEMeasurable (sampleStdDev X n) μ :=
    sampleStdDev_aemeasurable X (fun i => (hx i).aemeasurable) n
  have hSD : TendstoInMeasure μ (sampleStdDev X) atTop (fun _ => (1 : ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hsdm n).aestronglyMeasurable)
    simpa only [hv, Real.sqrt_one] using sampleStdDev_ae_tendsto X hind hid hSq
  have ht : TendstoInDistribution (studentTPivot X 0) atTop (id : ℝ → ℝ) (fun _ => μ) G := by
    simpa only [studentTPivot, centered, hmean, div_one, id_eq] using
      hZ.div_of_tendstoInMeasure_const one_ne_zero hSD hsdm
  have hTlaw (n : ℕ) (hn : 2 ≤ n) : μ.map (studentTPivot X 0 n) = studentTMeasure (n - 1) := by
    have hPivot : StudentTPivotLaw X 0 1 n μ :=
      ⟨hn, zero_lt_one, iIndepFun.precomp Fin.val_injective hind,
        fun i _ => by simpa [G] using hlaw i⟩
    exact hPivot.hasLaw_pivot.map_eq
  have hF (x : ℝ) : cdf G x = (Measure.map (id : ℝ → ℝ) G).real (Iic x) := by
    rw [Measure.map_id, cdf_eq_real]
  have hq' := tendsto_cdfQuantile_of_tendstoInDistribution ht hF
    (continuous_cdf_gaussianReal 0 (by norm_num : (1 : NNReal) ≠ 0))
    (strictMono_cdf_gaussianReal 0 (by norm_num : (1 : NNReal) ≠ 0)) hq
  rw [Measure.map_id] at hq'
  refine hq'.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  rw [hTlaw n hn]

private theorem gaussian_abs_interval {v : NNReal} (hv : v ≠ 0) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    let c := cdfQuantile (gaussianReal 0 1) (1 - α / 2) * √(v : ℝ)
    (gaussianReal 0 v).real {z | |z| ≤ c} = 1 - α := by
  let d := cdfQuantile (gaussianReal 0 1) (1 - α / 2)
  let c := d * √(v : ℝ)
  change (gaussianReal 0 v).real {z | |z| ≤ c} = _
  have hdp : 0 < d := cdfQuantile_gaussianReal_pos ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hcp : 0 < c := mul_pos hdp hσ
  have hq : (1 - α / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hstd : cdf (gaussianReal 0 1) d = 1 - α / 2 := cdf_cdfQuantile_eq_of_continuous _
    (continuous_cdf_gaussianReal 0 (by norm_num : (1 : NNReal) ≠ 0)) hq
  have hplus : cdf (gaussianReal 0 v) c = 1 - α / 2 := by
    rw [cdf_gaussianReal_eq_std 0 c hv, sub_zero]
    have hc : c / √(v : ℝ) = d := mul_div_cancel_right₀ d hσ.ne'
    rwa [hc]
  have hminus : cdf (gaussianReal 0 v) (-c) = α / 2 := by
    rw [cdf_gaussianReal_eq_std 0 (-c) hv, sub_zero, neg_div]
    have hc : c / √(v : ℝ) = d := mul_div_cancel_right₀ d hσ.ne'
    rw [hc, cdf_gaussianReal_neg, hstd]
    ring
  have hs : {z : ℝ | |z| ≤ c} = Icc (-c) c := by ext z; exact abs_le
  have hnc : -c ≤ c := by linarith
  letI := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv
  rw [hs, ← measureReal_congr Ioc_ae_eq_Icc, measureReal_def,
    MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ hnc)), hplus, hminus]
  ring

-- Compare the physical interval with its unnormalised margin. The sample scale may be zero.
private theorem margin_nonneg_iff_validation {E : Type*} (X : ℕ → E → ℝ) {n : ℕ}
    (hn : 0 < n) (ω : E) (model m c : ℝ) :
    0 ≤ c * sampleStdDev X n ω - |√(n : ℝ) * (sampleMean (fun i : Fin n => X i ω) - m)| ↔
      model - m ∈ validationInterval model (fun i : Fin n => X i ω) c := by
  have hnp : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [mem_validationInterval_iff, validationErrorEstimate]
  change 0 ≤ c * sampleStdDev X n ω - |√(n : ℝ) * (sampleMean (fun i : Fin n => X i ω) - m)| ↔
    |model - sampleMean (fun i : Fin n => X i ω) - (model - m)| ≤ c * sampleStdDev X n ω / √(n : ℝ)
  rw [show model - sampleMean (fun i : Fin n => X i ω) - (model - m) =
    -(sampleMean (fun i : Fin n => X i ω) - m) by ring, abs_neg, sub_nonneg, abs_mul,
    abs_of_pos hnp, le_div_iff₀ hnp]
  rw [mul_comm (√(n : ℝ))]

-- This scoped fixture exercises the same private equivalence as the coverage proof. On the
-- all-false outcome of fair Bernoulli sampling, the first two observations are both zero.
-- The population mean is 1/2. The totalised pivot is zero, but the interval excludes this mean.
example (model c : ℝ) :
    let X : ℕ → (ℕ → Bool) → ℝ := fun i ω => if ω i then 1 else 0
    let ω : ℕ → Bool := fun _ => false
    (model - (1 / 2 : ℝ) ∉ validationInterval model (fun i : Fin 2 => X i ω) c) ∧
      studentTPivot X (1 / 2) 2 ω = 0 := by
  let X : ℕ → (ℕ → Bool) → ℝ := fun i ω => if ω i then 1 else 0
  let ω : ℕ → Bool := fun _ => false
  change (model - (1 / 2 : ℝ) ∉ validationInterval model (fun i : Fin 2 => X i ω) c) ∧
    studentTPivot X (1 / 2) 2 ω = 0
  have hmean : sampleMean (fun i : Fin 2 => X i ω) = 0 := by
    rw [sampleMean_fin_eq_sum_range_div]
    simp [X, ω]
  have hs : sampleStdDev X 2 ω = 0 := by
    rw [sampleStdDev, sampleVarUnbiased_eq_sum_div, hmean]
    simp [X, ω]
  constructor
  · intro h
    have hm := (margin_nonneg_iff_validation X (n := 2) (by decide) ω model (1 / 2) c).mpr h
    rw [hs, hmean, mul_zero, sub_nonneg] at hm
    have hp : (0 : ℝ) < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    exact (not_le_of_gt (abs_pos.mpr (mul_ne_zero hp.ne' (by norm_num)))) hm
  · rw [studentTPivot, hs, div_zero]

/-- For an i.i.d. sequence of measurements with finite, positive variance, the coverage probability
of the validation interval for the fixed prediction minus the population mean tends to `1 - α`
for `0 < α < 1`. The interval uses the first `n` observations and the upper `α/2` Student t
critical point for `n - 1` degrees of freedom; values with `n < 2` do not affect the limit. -/
theorem validationInterval_coverage_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (model : ℝ) (X : ℕ → Ω → ℝ)
    (hIndep : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hSq : MemLp (X 0) 2 P) (hVar : 0 < variance (X 0) P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => P.real {ω | model - (∫ z, X 0 z ∂P) ∈
      validationInterval model (fun i : Fin n => X i ω)
        (cdfQuantile (studentTMeasure (n - 1)) (1 - α / 2))}) atTop (𝓝 (1 - α)) := by
  let v := (variance (X 0) P).toNNReal
  let G := gaussianReal 0 v
  have hv : (v : ℝ) = variance (X 0) P := Real.coe_toNNReal _ hVar.le
  have hv0 : v ≠ 0 := by
    intro h
    have hzero : (v : ℝ) = 0 := by rw [h] <;> rfl
    linarith
  let q := 1 - α / 2
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [q]; linarith [hα.2], by dsimp [q]; linarith [hα.1]⟩
  let qn (n : ℕ) := cdfQuantile (studentTMeasure (n - 1)) q
  let c := cdfQuantile (gaussianReal 0 1) q * √(v : ℝ)
  let width (n : ℕ) (ω : Ω) := qn n * sampleStdDev X n ω
  have hwidthm (n : ℕ) : AEMeasurable (width n) P :=
    (sampleStdDev_aemeasurable X (fun i => (hIdent i).aemeasurable_fst) n).const_mul _
  have hwidth : TendstoInMeasure P width atTop (fun _ => c) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (hwidthm n).aestronglyMeasurable)
    filter_upwards [sampleStdDev_ae_tendsto X hIndep hIdent hSq] with ω hω
    have hs : Tendsto (fun n => sampleStdDev X n ω) atTop (𝓝 (√(v : ℝ))) := by rwa [hv]
    exact (student_critical_tendsto hq).mul hs
  let margin (n : ℕ) (ω : Ω) := width n ω - |centered P X n ω|
  let limitMargin (z : ℝ) := c - |z|
  have hlim : TendstoInDistribution margin atTop limitMargin (fun _ => P) G :=
    (centered_clt X hIndep hIdent hSq).continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun p : ℝ × ℝ => p.2 - |p.1|) (by fun_prop) hwidth hwidthm
  have hm : Measurable limitMargin := by dsimp [limitMargin]; fun_prop
  have hfront : (G.map limitMargin) (frontier (Ici (0 : ℝ))) = 0 := by
    rw [frontier_Ici, Measure.map_apply hm (measurableSet_singleton (0 : ℝ))]
    letI := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) hv0
    have hnull : G ({c} ∪ {-c} : Set ℝ) = 0 := by
      apply le_antisymm (le_trans (measure_union_le _ _) ?_) bot_le
      simp only [measure_singleton, add_zero]
    apply measure_mono_null ?_ hnull
    intro z hz
    have h : c - |z| = 0 := mem_singleton_iff.mp hz
    have ha : |z| = c := by linarith
    simp only [mem_union, mem_singleton_iff]
    by_cases hz' : 0 ≤ z
    · left
      rwa [abs_of_nonneg hz'] at ha
    · right
      rw [abs_of_neg (lt_of_not_ge hz')] at ha
      linarith
  have hENN : Tendsto (fun n => (P.map (margin n)) (Ici (0 : ℝ))) atTop
      (𝓝 ((G.map limitMargin) (Ici (0 : ℝ)))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim.tendsto hfront
  have hReal : Tendsto (fun n => (P.map (margin n)).real (Ici (0 : ℝ))) atTop
      (𝓝 ((G.map limitMargin).real (Ici (0 : ℝ)))) :=
    (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top _ _) (measure_ne_top _ _)).mpr hENN
  have htarget : (G.map limitMargin).real (Ici (0 : ℝ)) = 1 - α := by
    rw [measureReal_def, Measure.map_apply hm measurableSet_Ici]
    have hs : limitMargin ⁻¹' Ici (0 : ℝ) = {z | |z| ≤ c} := by
      ext z
      simp [limitMargin, sub_nonneg]
    rw [hs]
    exact gaussian_abs_interval hv0 hα
  rw [htarget] at hReal
  refine hReal.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hset : margin n ⁻¹' Ici (0 : ℝ) = {ω | model - (∫ z, X 0 z ∂P) ∈
      validationInterval model (fun i : Fin n => X i ω) (qn n)} := by
    ext ω
    exact margin_nonneg_iff_validation X (by omega : 0 < n) ω model (∫ z, X 0 z ∂P) (qn n)
  simp only [measureReal_def]
  rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable n) measurableSet_Ici, hset] <;> rfl

end PhyslibExt.ValidationConfidenceInterval
