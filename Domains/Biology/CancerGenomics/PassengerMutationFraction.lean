/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.Distributions.ExponentialRatio
public import Mathlib.Probability.Distributions.Binomial

/-!
# Eventual fraction of a neutral passenger mutation

Condition on survival of the mutant founder. Each of the `z` other lineages survives with
probability `1 - δ`. The large-time model replaces the sizes of the surviving lineages by
independent exponential scales times a common growth factor. The distributional identities
below are exact for this approximation, not finite-time identities for a branching process.
The common exponential mean `b / (b - d)` cancels from the fraction.

Source: Ivana Bozic, Jeffrey M. Gerold, and Martin A. Nowak, “Quantifying Clonal and Subclonal
Passenger Mutations in Cancer Evolution”, PLoS Computational Biology 12(2) (2016), e1004731,
Methods, “Eventual fraction and time of appearance”, equations (8)–(17).
<https://doi.org/10.1371/journal.pcbi.1004731>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.PassengerMutationFraction

/-- Probability that exactly `i` of the `z` non-mutant lineages survive (equation (8)). -/
noncomputable def survivorWeight (z : ℕ) (δ : ℝ) (i : ℕ) : ℝ :=
  z.choose i * (1 - δ) ^ i * δ ^ (z - i)

private lemma weight_pgf (z : ℕ) (δ s : ℝ) :
    ∑ i ∈ Finset.range (z + 1), survivorWeight z δ i * s ^ i = ((1 - δ) * s + δ) ^ z := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  unfold survivorWeight
  ring

/-- Summing the conditional Beta CDFs over positive survivor counts gives the interior CDF
(equations (11)–(12)). The polynomial identity needs no restrictions on either real argument. -/
theorem binomial_cdf_identity (z : ℕ) (δ α : ℝ) :
    ∑ i ∈ Finset.Ico 1 (z + 1), survivorWeight z δ i * (1 - (1 - α) ^ i) =
      1 - (1 - α * (1 - δ)) ^ z := by
  rw [Finset.sum_Ico_eq_sub _ (by omega)]
  simp only [Finset.sum_range_one, pow_zero, sub_self, sub_zero, mul_sub, mul_one,
    Finset.sum_sub_distrib, weight_pgf]
  have h := weight_pgf z δ 1
  simp only [one_pow, mul_one, sub_add_cancel, one_pow] at h
  rw [h]
  congr 2
  ring

/-- The binomial weights are nonnegative and normalized, including the zero-survivor event. -/
theorem survivorWeight_probability (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    (∀ i, 0 ≤ survivorWeight z δ i) ∧
      ∑ i ∈ Finset.range (z + 1), survivorWeight z δ i = 1 := by
  constructor
  · intro i
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hδ.2) _))
      (pow_nonneg hδ.1 _)
  · simpa using weight_pgf z δ 1

/-- Fixation is the zero-survivor component of the binomial mixture. -/
@[simp] theorem survivorWeight_zero (z : ℕ) (δ : ℝ) : survivorWeight z δ 0 = δ ^ z := by
  simp [survivorWeight]

/-- The death–birth ratio is admissible, and the probability that all `z` other lineages
are extinct by time `t` tends to their fixation weight. -/
theorem extinction_limit {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (z : ℕ) :
    d / b ∈ Ico 0 1 ∧ Tendsto
      (fun t ↦ MathlibExt.Probability.LinearBirthDeath.extinctionProb b d t ^ z)
      atTop (𝓝 (survivorWeight z (d / b) 0)) := by
  have hb := hd.trans_lt hdb
  exact ⟨⟨div_nonneg hd hb.le, (div_lt_one hb).mpr hdb⟩, by
    simpa using (MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_lt hd hdb).pow z⟩

/-- Density of the continuous part, on the open unit interval (equation (14)). -/
noncomputable def density (z : ℕ) (δ α : ℝ) : ℝ :=
  z * (1 - δ) * (1 - α * (1 - δ)) ^ (z - 1)

private lemma continuous_density (z : ℕ) (δ : ℝ) : Continuous (density z δ) := by
  unfold density
  fun_prop

private lemma density_nonneg (z : ℕ) {δ x : ℝ} (hδ : δ ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    0 ≤ density z δ x := by
  have h := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hδ.2)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hδ.2))
    (pow_nonneg (by linarith [hδ.1]) _)

private lemma hasDerivAt_poly (z : ℕ) (δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - (1 - t * (1 - δ)) ^ z) (density z δ x) x := by
  convert (((((hasDerivAt_id x).mul_const (1 - δ)).const_sub 1).pow z).const_sub 1) using 1 <;>
    simp [density]
  ring

private lemma integral_density (z : ℕ) (δ a : ℝ) :
    ∫ x in 0..a, density z δ x = 1 - (1 - a * (1 - δ)) ^ z := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (fun x _ ↦ hasDerivAt_poly z δ x) ((continuous_density z δ).intervalIntegrable ..)

/-- Absolutely continuous subprobability measure of non-fixed fractions. -/
noncomputable def continuousPart (z : ℕ) (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (density z δ x))

/-- Law of the eventual fraction in the large-time model. Its continuous part uses Lebesgue
measure; the zero-survivor component is a point measure at one. -/
noncomputable def fractionLaw (z : ℕ) (δ : ℝ) : Measure ℝ :=
  continuousPart z δ + ENNReal.ofReal (survivorWeight z δ 0) • Measure.dirac 1

private lemma lintegral_density (z : ℕ) {δ a : ℝ} (hδ : δ ∈ Icc 0 1) (ha : a ∈ Icc 0 1) :
    ∫⁻ x in Ioc 0 a, ENNReal.ofReal (density z δ x) =
      ENNReal.ofReal (1 - (1 - a * (1 - δ)) ^ z) := by
  have hi := (continuous_density z δ).continuousOn.integrableOn_Icc (a := 0) (b := a)
    (μ := volume)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self) ?_,
    ← intervalIntegral.integral_of_le ha.1, integral_density]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := a))] with x hx
  exact density_nonneg z hδ ⟨hx.1.le, hx.2.trans ha.2⟩

/-- The subclonal density integrates to the missing mass after accounting for fixation. -/
theorem integral_density_unit (z : ℕ) (δ : ℝ) : ∫ x in 0..1, density z δ x = 1 - δ ^ z := by
  simpa using integral_density z δ 1

/-- The continuous part and the fixation atom together have total mass one. -/
theorem isProbabilityMeasure_fractionLaw (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    IsProbabilityMeasure (fractionLaw z δ) := by
  constructor
  have hpow : δ ^ z ≤ 1 := pow_le_one₀ hδ.1 hδ.2
  simp only [fractionLaw, continuousPart, add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul,
    mul_one, survivorWeight_zero]
  change (∫⁻ x in Ioc 0 1, ENNReal.ofReal (density z δ x)) + _ = 1
  rw [lintegral_density z hδ ⟨zero_le_one, le_rfl⟩]
  simp only [one_mul, sub_sub_cancel]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpow) (pow_nonneg hδ.1 _)]
  simp

/-- The CDF below the fixation point (including the lower endpoint). -/
theorem fractionLaw_cdf (z : ℕ) {δ α : ℝ} (hδ : δ ∈ Icc 0 1) (hα : α ∈ Ico 0 1) :
    (fractionLaw z δ).real (Iic α) = 1 - (1 - α * (1 - δ)) ^ z := by
  have hprod := mul_le_mul_of_nonneg_right hα.2.le (sub_nonneg.mpr hδ.2)
  have hbase : 0 ≤ 1 - α * (1 - δ) := by linarith [hδ.1]
  have hpow : (1 - α * (1 - δ)) ^ z ≤ 1 :=
    pow_le_one₀ hbase (sub_le_self _ (mul_nonneg hα.1 (sub_nonneg.mpr hδ.2)))
  simp only [measureReal_def, fractionLaw, continuousPart, add_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic,
    indicator_of_notMem (show 1 ∉ Iic α from not_le.mpr hα.2),
    smul_zero, add_zero, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict,
    measurableSet_Iic, Iic_inter_Ioc_of_le hα.2.le, lintegral_density z hδ ⟨hα.1, hα.2.le⟩,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hpow)]

/-- The singleton probability at one is exactly the zero-survivor weight. -/
theorem fractionLaw_atom (z : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (fractionLaw z δ).real {1} = δ ^ z := by
  have hn : continuousPart z δ {1} = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp)
  simp [measureReal_def, fractionLaw, hn, ENNReal.toReal_ofReal (pow_nonneg hδ z)]

/-- Strict survival tail, including the fixation event. The formula does not extend to `α = 1`. -/
theorem fractionLaw_tail (z : ℕ) {δ α : ℝ} (hδ : δ ∈ Icc 0 1) (hα : α ∈ Ico 0 1) :
    (fractionLaw z δ).real (Ioi α) = (1 - α * (1 - δ)) ^ z := by
  let := isProbabilityMeasure_fractionLaw z hδ
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, fractionLaw_cdf z hδ hα,
    sub_sub_cancel]

/-- Differentiating the actual interior CDF recovers the continuous density. -/
theorem hasDerivAt_fractionLaw_cdf (z : ℕ) {δ α : ℝ} (hδ : δ ∈ Icc 0 1) (hα : α ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ (fractionLaw z δ).real (Iic t)) (density z δ α) α := by
  apply (hasDerivAt_poly z δ α).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hα.1 hα.2] with t ht using fractionLaw_cdf z hδ ⟨ht.1.le, ht.2⟩

/-- First moment as the fixation probability plus the moment of the continuous part. -/
theorem expectation_eq_atom_add_integral (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    ∫ x, x ∂fractionLaw z δ = δ ^ z + ∫ x in 0..1, x * density z δ x := by
  let g (x : ℝ) := ENNReal.ofReal (density z δ x)
  have hm : Measurable g := ENNReal.measurable_ofReal.comp (continuous_density z δ).measurable
  have hf (x : ℝ) : g x < ⊤ := ENNReal.ofReal_lt_top
  have he (x : ℝ) (hx : x ∈ Ioc 0 1) : (g x).toReal • x = x * density z δ x := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (density_nonneg z hδ (Ioc_subset_Icc_self hx)), mul_comm]
  have hi : Integrable (fun x : ℝ ↦ x) (continuousPart z δ) := by
    apply (integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable (ae_of_all _ hf)).2
    exact ((continuous_id.mul (continuous_density z δ)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun x hx ↦ (he x hx).symm) measurableSet_Ioc
  rw [fractionLaw, integral_add_measure hi ((integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top), integral_smul_measure, integral_dirac, survivorWeight_zero,
    ENNReal.toReal_ofReal (pow_nonneg hδ.1 _), smul_eq_mul, mul_one, add_comm,
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  exact (integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ hf) _).trans
    (setIntegral_congr_fun measurableSet_Ioc he)

/-- Integral of the polynomial survival tail. Its value at the single endpoint `1` has no
influence on this Lebesgue integral. -/
theorem integral_survival (z : ℕ) {δ : ℝ} (hδ : δ < 1) :
    ∫ x in (0 : ℝ)..1, (1 - x * (1 - δ)) ^ z =
      (1 - δ ^ (z + 1)) / ((1 - δ) * (z + 1)) := by
  have hc : (1 - δ) * (z + 1 : ℝ) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hδ.ne') (by positivity)
  have hd (x : ℝ) := (hasDerivAt_poly (z + 1) δ x).div_const ((1 - δ) * (z + 1))
  have hs (x : ℝ) : density (z + 1) δ x / ((1 - δ) * (z + 1)) = (1 - x * (1 - δ)) ^ z := by
    rw [div_eq_iff hc]
    simp [density]
    ring
  simp_rw [hs] at hd
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun x _ ↦ hd x)
    ((by fun_prop : Continuous (fun x : ℝ ↦ (1 - x * (1 - δ)) ^ z)).intervalIntegrable ..)

/-- Exact expectation in the large-time model (equation (15)), including the fixation atom. -/
theorem expectation_fractionLaw (z : ℕ) {δ : ℝ} (hδ : δ ∈ Ico 0 1) :
    ∫ x, x ∂fractionLaw z δ = (1 - δ ^ (z + 1)) / ((1 - δ) * (z + 1)) := by
  rw [expectation_eq_atom_add_integral z ⟨hδ.1, hδ.2.le⟩, ← integral_survival z hδ.2]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hasDerivAt_poly z δ x)
    (continuous_const.intervalIntegrable ..) ((continuous_density z δ).intervalIntegrable ..)
  simp only [id_eq, one_mul, zero_mul, sub_sub_cancel, sub_zero] at h
  rw [h, intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
    ((by fun_prop : Continuous (fun x : ℝ ↦ (1 - x * (1 - δ)) ^ z)).intervalIntegrable ..)]
  simp

private lemma base_mem {α δ : ℝ} (ha : α ∈ Ioo 0 1) (hd : δ ∈ Ico 0 1) :
    1 - α * (1 - δ) ∈ Ioo 0 1 := by
  have h := mul_lt_mul_of_pos_right ha.2 (sub_pos.mpr hd.2)
  exact ⟨by linarith [hd.1], sub_lt_self _ (mul_pos ha.1 (sub_pos.mpr hd.2))⟩

/-- Likelihood (interior density) extended from positive integer counts to real counts. -/
noncomputable def likelihood (δ α t : ℝ) : ℝ :=
  (1 - δ) * t * (1 - α * (1 - δ)) ^ (t - 1)

/-- The real relaxation agrees with the density at every admissible integer count. -/
theorem likelihood_nat (δ α : ℝ) {z : ℕ} (hz : 1 ≤ z) : likelihood δ α z = density z δ α := by
  rw [likelihood, density, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hz, Real.rpow_natCast]
  ring

private lemma likelihood_shape_le {q : ℝ} (hq : q ∈ Ioo 0 1) {t : ℝ} (ht : 0 < t) :
    t * q ^ (t - 1) ≤ (-1 / Real.log q) * q ^ ((-1 / Real.log q) - 1) := by
  let m := -1 / Real.log q
  have hl := Real.log_neg hq.1 hq.2
  have hm : 0 < m := div_pos_of_neg_of_neg (by norm_num) hl
  apply (Real.log_le_log_iff (mul_pos ht (Real.rpow_pos_of_pos hq.1 _))
    (mul_pos hm (Real.rpow_pos_of_pos hq.1 _))).mp
  change Real.log (t * q ^ (t - 1)) ≤ Real.log (m * q ^ (m - 1))
  rw [Real.log_mul ht.ne' (Real.rpow_pos_of_pos hq.1 _).ne',
    Real.log_mul hm.ne' (Real.rpow_pos_of_pos hq.1 _).ne', Real.log_rpow hq.1, Real.log_rpow hq.1]
  have h := Real.log_le_sub_one_of_pos (div_pos ht hm)
  rw [Real.log_div ht.ne' hm.ne', show t / m = -(t * Real.log q) by simp [m, div_eq_mul_inv]] at h
  have he : m * Real.log q = -1 := div_mul_cancel₀ _ hl.ne
  linarith

/-- Equation (16) maximizes the likelihood over positive *real* counts. It is not in general
an integer maximizer, and can even be below one. -/
theorem maximum_likelihood {δ α : ℝ} (hd : δ ∈ Ico 0 1) (ha : α ∈ Ioo 0 1) :
    IsMaxOn (likelihood δ α) (Ioi 0) (-1 / Real.log (1 - α * (1 - δ))) := by
  apply isMaxOn_iff.mpr
  intro t ht
  simpa only [likelihood, mul_assoc] using mul_le_mul_of_nonneg_left
    (likelihood_shape_le (base_mem ha hd) ht) (sub_nonneg.mpr hd.2.le)

/-- Equation (17): maximizing the likelihood times the geometric prior `v (1-v)^(t-1)`
on the same real relaxation. -/
theorem maximum_a_posteriori {δ α v : ℝ} (hd : δ ∈ Ico 0 1) (ha : α ∈ Ioo 0 1)
    (hv : v ∈ Ioo 0 1) : IsMaxOn (fun t : ℝ ↦ v * (1 - v) ^ (t - 1) * likelihood δ α t)
      (Ioi 0) (-1 / (Real.log (1 - v) + Real.log (1 - α * (1 - δ)))) := by
  let q := 1 - α * (1 - δ)
  have hq : q ∈ Ioo 0 1 := base_mem ha hd
  have hp := sub_pos.mpr hv.2
  have hprod : (1 - v) * q ∈ Ioo 0 1 := ⟨mul_pos hp hq.1, by
    have := mul_lt_mul_of_pos_right (sub_lt_self 1 hv.1) hq.1
    linarith [hq.2]⟩
  have he (t : ℝ) : v * (1 - v) ^ (t - 1) * likelihood δ α t =
      (v * (1 - δ)) * (t * ((1 - v) * q) ^ (t - 1)) := by
    rw [Real.mul_rpow hp.le hq.1.le]
    unfold likelihood q
    ring
  apply isMaxOn_iff.mpr
  intro t ht
  rw [he, he, ← Real.log_mul hp.ne' hq.1.ne']
  exact mul_le_mul_of_nonneg_left (likelihood_shape_le hprod ht)
    (mul_nonneg hv.1.le (sub_nonneg.mpr hd.2.le))

/-- The small-prior-parameter approximation is a limit, not an equality at positive `v`. -/
theorem tendsto_map_to_ml {δ α : ℝ} (hd : δ ∈ Ico 0 1) (ha : α ∈ Ioo 0 1) :
    Tendsto (fun v : ℝ ↦ -1 / (Real.log (1 - v) + Real.log (1 - α * (1 - δ)))) (𝓝 0)
      (𝓝 (-1 / Real.log (1 - α * (1 - δ)))) := by
  have hq := base_mem ha hd
  have hl := (Real.log_neg hq.1 hq.2).ne
  have hc : ContinuousAt (fun v : ℝ ↦ -1 / (Real.log (1 - v) + Real.log (1 - α * (1 - δ)))) 0 := by
    fun_prop (disch := simp [hl])
  simpa using hc.tendsto

/-- At a fixed observed frequency the inferred real count increases with the death–birth ratio. -/
theorem strictMonoOn_ml {α : ℝ} (ha : α ∈ Ioo 0 1) :
    StrictMonoOn (fun δ : ℝ ↦ -1 / Real.log (1 - α * (1 - δ))) (Ico 0 1) := by
  intro d hd e he hde
  have hq := base_mem ha hd
  have hr := base_mem ha he
  have hlt := Real.log_lt_log hq.1 (show 1 - α * (1 - d) < 1 - α * (1 - e) by
    nlinarith [mul_pos ha.1 (sub_pos.mpr hde)])
  simpa only [div_neg, neg_div] using one_div_lt_one_div_of_lt
    (neg_pos.mpr (Real.log_neg hr.1 hr.2)) (neg_lt_neg hlt)

/-- With no extinction, the fraction measure itself is Mathlib's `Beta(1,i)`, for `i ≥ 1`. -/
theorem fractionLaw_pure_birth_eq_beta {i : ℕ} (hi : 0 < i) :
    fractionLaw i 0 = betaMeasure 1 i := by
  rw [betaMeasure_one_nat_eq_withDensity hi]
  simp [fractionLaw, continuousPart, density, hi.ne']

/-- All of the modeled mass lies at or below one. In particular the CDF really is one at one. -/
theorem fractionLaw_Iic_one (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    (fractionLaw z δ).real (Iic 1) = 1 := by
  let := isProbabilityMeasure_fractionLaw z hδ
  have h : fractionLaw z δ (Ioi 1) = 0 := by
    simp [fractionLaw, continuousPart, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict, inter_comm (Ioi (1 : ℝ)), Ioc_inter_Ioi,
      Measure.dirac_apply' _ measurableSet_Ioi]
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, h]
  simp

/-- The interior CDF is the mixture over surviving competitors; `i = 0` contributes only at one. -/
theorem fractionLaw_cdf_eq_binomial (z : ℕ) {δ α : ℝ} (hd : δ ∈ Icc 0 1) (ha : α ∈ Ico 0 1) :
    (fractionLaw z δ).real (Iic α) = ∑ i ∈ Finset.Ico 1 (z + 1),
      survivorWeight z δ i * (1 - (1 - α) ^ i) := by
  rw [fractionLaw_cdf z hd ha, binomial_cdf_identity]

/-- The weight in equation (8) is a singleton probability of the standard binomial measure. -/
theorem binomial_survivorWeight (z i : ℕ) {δ : ℝ} (hd : δ ∈ Icc 0 1) :
    (binomial z ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩).real {i} =
      survivorWeight z δ i := by
  rw [binomial_real_singleton]
  simp [survivorWeight]

/-- Equations (9)–(10), conditional on the stated rescaled lineage limits. The common growth
factor cancels; the assertion does not postulate convergence of an underlying Markov chain. -/
theorem tendsto_fraction_of_rescaled {b d v s : ℝ} {X Y : ℝ → ℝ}
    (hx : Tendsto (fun t ↦ X t / Real.exp ((b - d) * t)) atTop (𝓝 v))
    (hy : Tendsto (fun t ↦ Y t / Real.exp ((b - d) * t)) atTop (𝓝 s)) (h : v + s ≠ 0) :
    Tendsto (fun t ↦ X t / (X t + Y t)) atTop (𝓝 (v / (v + s))) := by
  apply (hx.div (hx.add hy) h).congr
  intro t
  dsimp
  rw [← add_div, div_div_div_cancel_right₀ (Real.exp_ne_zero _)]

/-- In the absence of deaths the mean is the symmetric founder share `1/(z+1)`. -/
theorem expectation_pure_birth (z : ℕ) : ∫ x, x ∂fractionLaw z 0 = 1 / (z + 1) := by
  simpa using expectation_fractionLaw z (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)

private lemma expectation_eq_geom (z : ℕ) {δ : ℝ} (hd : δ ∈ Ico 0 1) :
    ∫ x, x ∂fractionLaw z δ = (∑ k ∈ Finset.range (z + 1), δ ^ k) / (z + 1) := by
  rw [expectation_fractionLaw z hd, geom_sum_eq hd.2.ne]
  have hc : (z : ℝ) + 1 ≠ 0 := by positivity
  field_simp [sub_ne_zero.mpr hd.2.ne, sub_ne_zero.mpr hd.2.ne']
  ring

/-- With at least one competitor the expected fraction strictly increases with extinction. -/
theorem strictMonoOn_expectation {z : ℕ} (hz : 0 < z) :
    StrictMonoOn (fun δ ↦ ∫ x, x ∂fractionLaw z δ) (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  dsimp only
  rw [expectation_eq_geom z ha, expectation_eq_geom z hb]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply Finset.sum_lt_sum (fun k _ ↦ pow_le_pow_left₀ ha.1 hab.le k)
  exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hab⟩

/-- In the high-death limit the expected fraction tends to one, rather than `1/(z+1)`. -/
theorem tendsto_expectation_one (z : ℕ) :
    Tendsto (fun δ ↦ ∫ x, x ∂fractionLaw z δ) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 1) := by
  apply tendsto_nhdsWithin_congr (fun _ h ↦ (expectation_eq_geom z h).symm)
  have hc : Continuous (fun δ : ℝ ↦ (∑ k ∈ Finset.range (z + 1), δ ^ k) / (z + 1)) := by
    fun_prop
  have hz : (z : ℝ) + 1 ≠ 0 := by positivity
  simpa [hz] using (hc.continuousAt (x := 1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ico (0 : ℝ) 1))

/-- For an integer count the consecutive-likelihood comparison, rather than rounding a
stationary point, determines whether adding one more cell improves the fit. -/
theorem density_succ_le_iff {δ α : ℝ} (hd : δ ∈ Ico 0 1) (ha : α ∈ Ioo 0 1)
    {z : ℕ} (hz : 0 < z) : density (z + 1) δ α ≤ density z δ α ↔
      (z + 1 : ℝ) * (1 - α * (1 - δ)) ≤ z := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have hp := (base_mem ha hd).1
  have h : 0 < (1 - δ) * (1 - α * (1 - δ)) ^ n :=
    mul_pos (sub_pos.mpr hd.2) (pow_pos hp n)
  simp only [density, Nat.cast_add_one, Nat.succ_sub_one, pow_succ]
  rw [← mul_le_mul_iff_left₀ h (b := (n + 1 + 1 : ℝ) * (1 - α * (1 - δ))) (c := n + 1)]
  constructor <;> intro H <;> linarith only [H]

/-- Draw the eventual share conditional on the number of surviving competitors. No competitors
means fixation. Otherwise take the pushforward of independent exponential coordinates by their
normalized first coordinate; this definition does not use the density of `fractionLaw`. -/
noncomputable def conditionalFractionLaw (i : ℕ) : Measure ℝ :=
  if i = 0 then Measure.dirac 1 else
    (Measure.pi fun _ : Fin (i + 1) ↦ expMeasure 1).map
      (fun v ↦ v 0 / (v 0 + ∑ j : Fin i, v j.succ))

/-- With a positive number of competitors the exponential sampling step is exactly Beta. -/
theorem conditionalFractionLaw_eq_beta {i : ℕ} (hi : 0 < i) :
    conditionalFractionLaw i = betaMeasure 1 i := by
  let := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  rw [conditionalFractionLaw, ite_eq_right hi.ne']
  exact (hasLaw_exponential_ratio hi (V := fun j (v : Fin (i + 1) → ℝ) ↦ v j)
    (fun j ↦ measurable_pi_apply j)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin (i + 1) ↦ expMeasure 1) j).hasLaw)
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))).map_eq

private lemma conditionalFractionLaw_eq_pure_birth (i : ℕ) :
    conditionalFractionLaw i = fractionLaw i 0 := by
  rcases i with _ | n
  · simp [conditionalFractionLaw, fractionLaw, continuousPart, density]
  · exact (conditionalFractionLaw_eq_beta n.succ_pos).trans
      (fractionLaw_pure_birth_eq_beta n.succ_pos).symm

private lemma real_Iic_all (z : ℕ) {δ : ℝ} (hd : δ ∈ Icc 0 1) (a : ℝ) :
    (fractionLaw z δ).real (Iic a) =
      if a < 0 then 0 else if a < 1 then 1 - (1 - a * (1 - δ)) ^ z else 1 := by
  let := isProbabilityMeasure_fractionLaw z hd
  split_ifs with h h'
  · apply measureReal_mono_null (Iic_subset_Iic.mpr h.le)
    simpa using fractionLaw_cdf z hd (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
  · exact fractionLaw_cdf z hd ⟨le_of_not_gt h, h'⟩
  · exact le_antisymm measureReal_le_one ((fractionLaw_Iic_one z hd).symm.trans_le
      (measureReal_mono (Iic_subset_Iic.mpr (le_of_not_gt h'))))

/-- The law of the two-stage large-time model: mixing the actual conditional exponential-ratio
laws by binomial survivor probabilities gives `fractionLaw`, as measures on all Borel sets.
The zero-survivor component is a point mass at one, not a `Beta(1,0)` distribution. -/
theorem fractionLaw_eq_survivor_mixture (z : ℕ) {δ : ℝ} (hd : δ ∈ Icc 0 1) :
    fractionLaw z δ = ∑ i ∈ Finset.range (z + 1),
      (binomial z ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩) {i} •
        conditionalFractionLaw i := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩
  let := isProbabilityMeasure_fractionLaw z hd
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let _ (i : ℕ) := isProbabilityMeasure_fractionLaw i h0
  simp_rw [conditionalFractionLaw_eq_pure_birth]
  apply Measure.ext_of_Iic
  intro a
  have hf (i : ℕ) : (binomial z p) {i} * fractionLaw i 0 (Iic a) ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [sum_apply]
  simp only [smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr
    (fun i _ ↦ hf i))).mp
  rw [ENNReal.toReal_sum (fun i _ ↦ hf i)]
  have hw (i : ℕ) : (binomial z p).real {i} = survivorWeight z δ i := binomial_survivorWeight z i hd
  simp only [ENNReal.toReal_mul, ← measureReal_def, hw,
    real_Iic_all z hd, fun i ↦ real_Iic_all i h0, sub_zero, mul_one]
  split_ifs with h h'
  · simp
  · have H := binomial_cdf_identity z δ a
    rw [Finset.sum_Ico_eq_sub _ (by omega)] at H
    simpa using H.symm
  · simpa using (survivorWeight_probability z hd).2.symm

/-- Draw the survivor count first, then draw from its conditional law. This is the measure-bind
form of the finite-mixture identity, with the count sampled by Mathlib's binomial measure. -/
theorem binomial_bind_conditionalFractionLaw (z : ℕ) {δ : ℝ} (hd : δ ∈ Icc 0 1) :
    (binomial z ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩).bind conditionalFractionLaw =
      fractionLaw z δ := by
  rw [fractionLaw_eq_survivor_mixture z hd]
  ext1 s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  conv_lhs => rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
  rw [sum_apply]
  have hI : Finset.Iic z = Finset.range (z + 1) := by ext i; simp
  rw [hI]
  apply Finset.sum_congr rfl
  intro i _
  simp [lintegral_smul_measure, smul_apply, binomial_singleton]

end Domains.Biology.CancerGenomics.PassengerMutationFraction
