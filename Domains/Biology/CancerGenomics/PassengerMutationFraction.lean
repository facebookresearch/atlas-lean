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
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Eventual fraction of a neutral passenger mutation

A cell divides at rate `b` and dies at rate `d`, with `0 ≤ d < b`. Condition on survival of the
neutral mutant founder, and let `z` count the other cells present when it arose. Each of these
`z` independent lineages dies out with probability `δ = d/b`. In the large-time approximation,
each surviving lineage has size `exp((b-d)t) V`, with independent exponential scales of rate
`(b-d)/b` and mean `b/(b-d)`. The growth factor cancels in the mutant fraction. The following
laws are exact for this approximation, not finite-time identities for the birth–death process.

Source: Ivana Bozic, Jeffrey M. Gerold, and Martin A. Nowak, “Quantifying Clonal and Subclonal
Passenger Mutations in Cancer Evolution”, PLoS Computational Biology 12(2) (2016), e1004731,
Methods, “Eventual fraction and time of appearance”, equations (8)–(17).
<https://doi.org/10.1371/journal.pcbi.1004731>
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.CancerGenomics.PassengerMutationFraction

/-- For natural counts `z,i` and real `δ`, set `wᵢ = C(z,i)(1-δ)^i δ^(z-i)` (zero for `i > z`).
For `0 ≤ δ ≤ 1` this is the probability that exactly `i` of `z` independent lineages survive when
each dies out with probability `δ` (Eq. (8)). -/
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

/-- For every natural `z` and real `δ, α`, the binomial weights `wᵢ = C(z,i)(1-δ)^i δ^(z-i)`
satisfy `∑_{i=1}^z wᵢ [1-(1-α)^i] = 1-[1-α(1-δ)]^z` (Eqs. (11)–(12)). -/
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

/-- For any natural `z` and `0 ≤ δ ≤ 1`, the weights `wᵢ = C(z,i)(1-δ)^i δ^(z-i)` are nonnegative
for every natural `i` and satisfy `∑_{i=0}^z wᵢ = 1`. -/
theorem survivorWeight_probability (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    (∀ i, 0 ≤ survivorWeight z δ i) ∧
      ∑ i ∈ Finset.range (z + 1), survivorWeight z δ i = 1 := by
  constructor
  · intro i
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hδ.2) _))
      (pow_nonneg hδ.1 _)
  · simpa using weight_pgf z δ 1

/-- For every natural `z` and real `δ`, the zero-survivor weight is `w₀ = δ^z`. For `0 ≤ δ ≤ 1` it
is the probability that all `z` competitors die out. -/
@[simp] theorem survivorWeight_zero (z : ℕ) (δ : ℝ) : survivorWeight z δ 0 = δ ^ z := by
  simp [survivorWeight]

/-- If the per-cell birth and death rates satisfy `0 ≤ d < b`, then `0 ≤ d/b < 1`. -/
lemma death_div_birth_mem_Ico {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) : d / b ∈ Ico 0 1 :=
  ⟨div_nonneg hd (hd.trans hdb.le), (div_lt_one (hd.trans_lt hdb)).mpr hdb⟩

/-- For `0 ≤ d < b` and any `z : ℕ`, the probability `extinctionProb b d t ^ z` that all `z`
independent lineages are extinct by time `t` tends to `(d/b)^z` as `t → ∞`. -/
theorem tendsto_extinctionProb_pow {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (z : ℕ) :
    Tendsto (fun t ↦ MathlibExt.Probability.LinearBirthDeath.extinctionProb b d t ^ z)
      atTop (𝓝 ((d / b) ^ z)) :=
  (MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_lt hd hdb).pow z

/-- For any natural `z` and real `δ, α`, set `f_z(α) = z(1-δ)[1-α(1-δ)]^(z-1)`, with natural
subtraction in the exponent. For `0 ≤ δ ≤ 1` this is the Lebesgue density of non-fixed fractions
on `0 < α < 1` (Eq. (14)). -/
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

/-- For any natural `z` and real `δ`, weight Lebesgue measure on `(0,1]` by `max(f_z(x),0)`, where
`f_z(x) = z(1-δ)[1-x(1-δ)]^(z-1)`. For `0 ≤ δ ≤ 1` its mass is `1-δ^z`. -/
noncomputable def continuousPart (z : ℕ) (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (density z δ x))

/-- For any natural `z` and real `δ`, add a point mass of weight `max(δ^z,0)` at one to Lebesgue
measure on `(0,1]` with density `max(z(1-δ)[1-x(1-δ)]^(z-1),0)`. For `0 ≤ δ ≤ 1` this is the
probability law of the surviving founder’s fraction in the large-time model. -/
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

/-- For every natural `z` and real `δ`, `∫₀¹ f_z(x) dx = 1-δ^z` for the polynomial
`f_z(x) = z(1-δ)[1-x(1-δ)]^(z-1)`. For `0 ≤ δ ≤ 1` this is the mass outside fixation. -/
theorem integral_density_unit (z : ℕ) (δ : ℝ) : ∫ x in 0..1, density z δ x = 1 - δ ^ z := by
  simpa using integral_density z δ 1

/-- For any natural `z` and `0 ≤ δ ≤ 1`, `fractionLaw z δ` has total mass `1`: the continuous mass
`1-δ^z` and the atom `δ^z` at one sum to one. -/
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

/-- For any natural `z`, `0 ≤ δ ≤ 1` and `0 ≤ α < 1`, the eventual fraction has CDF
`P(x ≤ α) = 1-[1-α(1-δ)]^z` (Eq. (12)). -/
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

/-- For any natural `z` and real `δ ≥ 0`, `fractionLaw z δ` gives the singleton `{1}` mass `δ^z`.
For `δ ≤ 1` this is the fixation probability. -/
theorem fractionLaw_atom (z : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (fractionLaw z δ).real {1} = δ ^ z := by
  have hn : continuousPart z δ {1} = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp)
  simp [measureReal_def, fractionLaw, hn, ENNReal.toReal_ofReal (pow_nonneg hδ z)]

/-- For any natural `z`, `0 ≤ δ ≤ 1` and `0 ≤ α < 1`, the strict upper tail is
`P(x > α) = [1-α(1-δ)]^z`, including fixation at one. -/
theorem fractionLaw_tail (z : ℕ) {δ α : ℝ} (hδ : δ ∈ Icc 0 1) (hα : α ∈ Ico 0 1) :
    (fractionLaw z δ).real (Ioi α) = (1 - α * (1 - δ)) ^ z := by
  let := isProbabilityMeasure_fractionLaw z hδ
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, fractionLaw_cdf z hδ hα,
    sub_sub_cancel]

/-- For any natural `z`, `0 ≤ δ ≤ 1` and `0 < α < 1`, the CDF `P(x ≤ α)` has derivative
`f_z(α) = z(1-δ)[1-α(1-δ)]^(z-1)` (Eqs. (13)–(14)). -/
theorem hasDerivAt_fractionLaw_cdf (z : ℕ) {δ α : ℝ} (hδ : δ ∈ Icc 0 1) (hα : α ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ (fractionLaw z δ).real (Iic t)) (density z δ α) α := by
  apply (hasDerivAt_poly z δ α).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hα.1 hα.2] with t ht using fractionLaw_cdf z hδ ⟨ht.1.le, ht.2⟩

/-- For any natural `z` and `0 ≤ δ ≤ 1`, `E[x] = δ^z + ∫₀¹ α f_z(α) dα`, where `δ^z` is the atom
at one and `f_z(α) = z(1-δ)[1-α(1-δ)]^(z-1)` (Eq. (15)). -/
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

/-- For any natural `z` and real `δ < 1`, `∫₀¹ [1-x(1-δ)]^z dx = (1-δ^(z+1))/((1-δ)(z+1))`. For
`0 ≤ δ < 1` the integrand equals the strict upper tail on `[0,1)`. -/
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

/-- For any natural `z` and `0 ≤ δ < 1`, the mean of `fractionLaw z δ`, including the fixation
atom, is `E[x] = (1-δ^(z+1))/((1-δ)(z+1))` (Eq. (15)). -/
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

/-- For real `δ, α, t`, set `L(t) = (1-δ)t[1-α(1-δ)]^(t-1)` with real exponent. For `0 ≤ δ < 1`,
`0 < α < 1` and `t > 0`, this is the positive-real relaxation of the interior likelihood. -/
noncomputable def likelihood (δ α t : ℝ) : ℝ :=
  (1 - δ) * t * (1 - α * (1 - δ)) ^ (t - 1)

/-- For all real `δ, α` and natural `z ≥ 1`, `likelihood δ α z = density z δ α`, namely
`z(1-δ)[1-α(1-δ)]^(z-1)`. -/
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

/-- For `0 ≤ δ < 1` and `0 < α < 1`, the likelihood `L(t) = (1-δ)t q^(t-1)`, where `q = 1-α(1-δ)`,
is maximized over positive real counts `t` at `-1/log q` (Eq. (16)). This optimizer need not be an
integer or even at least one. -/
theorem maximum_likelihood {δ α : ℝ} (hd : δ ∈ Ico 0 1) (ha : α ∈ Ioo 0 1) :
    IsMaxOn (likelihood δ α) (Ioi 0) (-1 / Real.log (1 - α * (1 - δ))) := by
  apply isMaxOn_iff.mpr
  intro t ht
  simpa only [likelihood, mul_assoc] using mul_le_mul_of_nonneg_left
    (likelihood_shape_le (base_mem ha hd) ht) (sub_nonneg.mpr hd.2.le)

/-- For `0 ≤ δ < 1`, `0 < α < 1` and `0 < v < 1`, the likelihood times the geometric prior,
`v(1-v)^(t-1) L(t)`, is maximized over real `t > 0` at `-1/(log(1-v) + log(1-α(1-δ)))` (Eq.
(17)). -/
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

/-- For `0 ≤ δ < 1` and `0 < α < 1`, put `q = 1-α(1-δ)`. As the real parameter `v → 0`,
`-1/(log(1-v) + log q) → -1/log q`: the real MAP estimate tends to the ML estimate (Eq. (17)). -/
theorem tendsto_map_to_ml {δ α : ℝ} (hd : δ ∈ Ico 0 1) (ha : α ∈ Ioo 0 1) :
    Tendsto (fun v : ℝ ↦ -1 / (Real.log (1 - v) + Real.log (1 - α * (1 - δ)))) (𝓝 0)
      (𝓝 (-1 / Real.log (1 - α * (1 - δ)))) := by
  have hq := base_mem ha hd
  have hl := (Real.log_neg hq.1 hq.2).ne
  have hc : ContinuousAt (fun v : ℝ ↦ -1 / (Real.log (1 - v) + Real.log (1 - α * (1 - δ)))) 0 := by
    fun_prop (disch := simp [hl])
  simpa using hc.tendsto

/-- For each fixed `0 < α < 1`, the real ML estimate `-1/log(1-α(1-δ))` is strictly increasing in
`δ` on `[0,1)`. -/
theorem strictMonoOn_ml {α : ℝ} (ha : α ∈ Ioo 0 1) :
    StrictMonoOn (fun δ : ℝ ↦ -1 / Real.log (1 - α * (1 - δ))) (Ico 0 1) := by
  intro d hd e he hde
  have hq := base_mem ha hd
  have hr := base_mem ha he
  have hlt := Real.log_lt_log hq.1 (show 1 - α * (1 - d) < 1 - α * (1 - e) by
    nlinarith [mul_pos ha.1 (sub_pos.mpr hde)])
  simpa only [div_neg, neg_div] using one_div_lt_one_div_of_lt
    (neg_pos.mpr (Real.log_neg hr.1 hr.2)) (neg_lt_neg hlt)

/-- With `δ = 0` and a natural number `i ≥ 1` of competitors, `fractionLaw i 0 = Beta(1,i)` as
measures on the real line. -/
theorem fractionLaw_pure_birth_eq_beta {i : ℕ} (hi : 0 < i) :
    fractionLaw i 0 = betaMeasure 1 i := by
  rw [betaMeasure_one_nat_eq_withDensity hi]
  simp [fractionLaw, continuousPart, density, hi.ne']

/-- For any natural `z` and `0 ≤ δ ≤ 1`, `P(x ≤ 1) = 1` under `fractionLaw z δ`, including the
fixation atom. -/
theorem fractionLaw_Iic_one (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    (fractionLaw z δ).real (Iic 1) = 1 := by
  let := isProbabilityMeasure_fractionLaw z hδ
  have h : fractionLaw z δ (Ioi 1) = 0 := by
    simp [fractionLaw, continuousPart, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict, inter_comm (Ioi (1 : ℝ)), Ioc_inter_Ioi,
      Measure.dirac_apply' _ measurableSet_Ioi]
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, h]
  simp

/-- For any natural `z`, `0 ≤ δ ≤ 1` and `0 ≤ α < 1`, the mixture CDF is
`P(x ≤ α) = ∑_{i=1}^z C(z,i)(1-δ)^i δ^(z-i)[1-(1-α)^i]`. The zero-survivor term is absent below
one (Eq. (11)). -/
theorem fractionLaw_cdf_eq_binomial (z : ℕ) {δ α : ℝ} (hd : δ ∈ Icc 0 1) (ha : α ∈ Ico 0 1) :
    (fractionLaw z δ).real (Iic α) = ∑ i ∈ Finset.Ico 1 (z + 1),
      survivorWeight z δ i * (1 - (1 - α) ^ i) := by
  rw [fractionLaw_cdf z hd ha, binomial_cdf_identity]

/-- For all natural `z,i` and `0 ≤ δ ≤ 1`, `Binomial(z,1-δ)` gives `{i}` probability
`C(z,i)(1-δ)^i δ^(z-i)`, zero when `i > z` (Eq. (8)). -/
theorem binomial_survivorWeight (z i : ℕ) {δ : ℝ} (hd : δ ∈ Icc 0 1) :
    (binomial z ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩).real {i} =
      survivorWeight z δ i := by
  rw [binomial_real_singleton]
  simp [survivorWeight]

/-- For real `b,d,v,s` and functions `X,Y : ℝ → ℝ`, if `X(t)/exp((b-d)t) → v` and
`Y(t)/exp((b-d)t) → s` as `t → ∞`, with `v+s ≠ 0`, then `X(t)/(X(t)+Y(t)) → v/(v+s)`. -/
theorem tendsto_fraction_of_rescaled {b d v s : ℝ} {X Y : ℝ → ℝ}
    (hx : Tendsto (fun t ↦ X t / Real.exp ((b - d) * t)) atTop (𝓝 v))
    (hy : Tendsto (fun t ↦ Y t / Real.exp ((b - d) * t)) atTop (𝓝 s)) (h : v + s ≠ 0) :
    Tendsto (fun t ↦ X t / (X t + Y t)) atTop (𝓝 (v / (v + s))) := by
  apply (hx.div (hx.add hy) h).congr
  intro t
  dsimp
  rw [← add_div, div_div_div_cancel_right₀ (Real.exp_ne_zero _)]

/-- For any natural `z` and no deaths (`δ = 0`), the mean of `fractionLaw z 0` is `1/(z+1)`. -/
theorem expectation_pure_birth (z : ℕ) : ∫ x, x ∂fractionLaw z 0 = 1 / (z + 1) := by
  simpa using expectation_fractionLaw z (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)

private lemma expectation_eq_geom (z : ℕ) {δ : ℝ} (hd : δ ∈ Ico 0 1) :
    ∫ x, x ∂fractionLaw z δ = (∑ k ∈ Finset.range (z + 1), δ ^ k) / (z + 1) := by
  rw [expectation_fractionLaw z hd, geom_sum_eq hd.2.ne]
  have hc : (z : ℝ) + 1 ≠ 0 := by positivity
  field_simp [sub_ne_zero.mpr hd.2.ne, sub_ne_zero.mpr hd.2.ne']
  ring

/-- For natural `z ≥ 1`, `δ ↦ E[x]` under `fractionLaw z δ` is strictly increasing on `[0,1)`,
where `E[x] = (1-δ^(z+1))/((1-δ)(z+1))`. -/
theorem strictMonoOn_expectation {z : ℕ} (hz : 0 < z) :
    StrictMonoOn (fun δ ↦ ∫ x, x ∂fractionLaw z δ) (Ico (0 : ℝ) 1) := by
  intro a ha b hb hab
  dsimp only
  rw [expectation_eq_geom z ha, expectation_eq_geom z hb]
  apply div_lt_div_of_pos_right _ (by positivity)
  apply Finset.sum_lt_sum (fun k _ ↦ pow_le_pow_left₀ ha.1 hab.le k)
  exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hab⟩

/-- For each natural `z`, the mean of `fractionLaw z δ` tends to one as `δ → 1` within `[0,1)`:
`lim_{δ→1⁻} (1-δ^(z+1))/((1-δ)(z+1)) = 1`. -/
theorem tendsto_expectation_one (z : ℕ) :
    Tendsto (fun δ ↦ ∫ x, x ∂fractionLaw z δ) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 1) := by
  apply tendsto_nhdsWithin_congr (fun _ h ↦ (expectation_eq_geom z h).symm)
  have hc : Continuous (fun δ : ℝ ↦ (∑ k ∈ Finset.range (z + 1), δ ^ k) / (z + 1)) := by
    fun_prop
  have hz : (z : ℝ) + 1 ≠ 0 := by positivity
  simpa [hz] using (hc.continuousAt (x := 1)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ico (0 : ℝ) 1))

/-- For `0 ≤ δ < 1`, `0 < α < 1` and natural `z ≥ 1`, `f_{z+1}(α) ≤ f_z(α)` if and only if
`(z+1)[1-α(1-δ)] ≤ z`. -/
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

/-- For `i = 0` the conditional fraction is the point mass at one. For `i ≥ 1` it is the
pushforward of the `(i+1)`-fold product of `expMeasure r` by `v ↦ v₀/(v₀ + ⋯ + vᵢ)`. For `r > 0`
this samples the share of a surviving founder among `i` surviving competitors. -/
noncomputable def conditionalFractionLaw (r : ℝ) (i : ℕ) : Measure ℝ :=
  if i = 0 then Measure.dirac 1 else
    (Measure.pi fun _ : Fin (i + 1) ↦ expMeasure r).map
      (fun v ↦ v 0 / (v 0 + ∑ j : Fin i, v j.succ))

/-- For every common rate `r > 0` and `i ≥ 1` surviving competitors, the conditional law of
`V₀/(V₀ + ⋯ + Vᵢ)` for independent `Exp(r)` scales is `Beta(1,i)` (Eq. (10)). -/
theorem conditionalFractionLaw_eq_beta {r : ℝ} (hr : 0 < r) {i : ℕ} (hi : 0 < i) :
    conditionalFractionLaw r i = betaMeasure 1 i := by
  let := isProbabilityMeasure_expMeasure hr
  rw [conditionalFractionLaw, ite_eq_right hi.ne']
  exact (hasLaw_exponential_ratio hr hi (V := fun j (v : Fin (i + 1) → ℝ) ↦ v j)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin (i + 1) ↦ expMeasure r) j).hasLaw)
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))).map_eq

private lemma conditionalFractionLaw_eq_pure_birth {r : ℝ} (hr : 0 < r) (i : ℕ) :
    conditionalFractionLaw r i = fractionLaw i 0 := by
  rcases i with _ | n
  · simp [conditionalFractionLaw, fractionLaw, continuousPart, density]
  · exact (conditionalFractionLaw_eq_beta hr n.succ_pos).trans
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

/-- For any natural `z`, `0 ≤ δ ≤ 1` and `r > 0`, `fractionLaw z δ = ∑_{i=0}^z P(I=i) Kᵣ(i)` as
measures, where `I ~ Binomial(z,1-δ)`, `Kᵣ(0)` is the point mass at one, and `Kᵣ(i)` for `i ≥ 1`
is the normalized first share of `i+1` independent `Exp(r)` variables. -/
theorem fractionLaw_eq_survivor_mixture (z : ℕ) {δ r : ℝ} (hd : δ ∈ Icc 0 1) (hr : 0 < r) :
    fractionLaw z δ = ∑ i ∈ Finset.range (z + 1),
      (binomial z ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩) {i} •
        conditionalFractionLaw r i := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩
  let := isProbabilityMeasure_fractionLaw z hd
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let _ (i : ℕ) := isProbabilityMeasure_fractionLaw i h0
  simp_rw [conditionalFractionLaw_eq_pure_birth hr]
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

/-- For any natural `z`, `0 ≤ δ ≤ 1` and `r > 0`,
`Binomial(z,1-δ).bind (conditionalFractionLaw r) = fractionLaw z δ`: first sample the survivor
count, then the fraction at that count. -/
theorem binomial_bind_conditionalFractionLaw (z : ℕ) {δ r : ℝ} (hd : δ ∈ Icc 0 1) (hr : 0 < r) :
    (binomial z ⟨1 - δ, sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩).bind (conditionalFractionLaw r) =
      fractionLaw z δ := by
  rw [fractionLaw_eq_survivor_mixture z hd hr]
  ext1 s hs
  rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable]
  conv_lhs => rw [binomial_eq_sum_dirac, lintegral_finsetSum_measure]
  rw [sum_apply]
  have hI : Finset.Iic z = Finset.range (z + 1) := by ext i; simp
  rw [hI]
  apply Finset.sum_congr rfl
  intro i _
  simp [lintegral_smul_measure, smul_apply, binomial_singleton]

/-- In the large-time model of a surviving neutral founder, let `0 ≤ d < b`, `δ = d/b` and
`z ≥ 1`. Draw `i ~ Binomial(z,1-δ)`; at `i = 0` set `x = 1`, otherwise take the founder’s share
among `i+1` independent exponentials of rate `(b-d)/b` and mean `b/(b-d)`. Given `i ≥ 1`, this
share has law `Beta(1,i)`; the full mixture is `fractionLaw z δ`. The probability all `z`
competitors are extinct by time `t` tends to `δ^z = P(x=1)`. For `0 ≤ α < 1` the CDF is
`∑_{i=1}^z C(z,i)(1-δ)^i δ^(z-i)[1-(1-α)^i] = 1-q^z`, where `q = 1-α(1-δ)`; the CDF at one is one.
On `0 < α < 1` its density is `f_z(α) = z(1-δ)q^(z-1)`. The mean is
`δ^z + ∫₀¹ α f_z(α) dα = (1-δ^(z+1))/((1-δ)(z+1))`, strictly increasing from `1/(z+1)` at no
deaths to a limit of one as `δ → 1⁻`. For `0 < α < 1` the positive-real ML estimate is `-1/log q`,
strictly increasing in `δ`. With geometric prior `v(1-v)^(t-1)`, `0 < v < 1`, the positive-real
MAP estimate is `-1/(log(1-v)+log q)`, tending to the ML estimate as `v → 0` (Eqs. (8)–(17)). -/
theorem eventual_passenger_fraction {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) {z : ℕ} (hz : 1 ≤ z) :
    let δ := d / b
    let p : Icc (0 : ℝ) 1 := ⟨1 - δ, sub_nonneg.mpr (death_div_birth_mem_Ico hd hdb).2.le,
      sub_le_self _ (death_div_birth_mem_Ico hd hdb).1⟩
    let μ := (binomial z p).bind (conditionalFractionLaw ((b - d) / b))
    μ = fractionLaw z δ ∧
    (∫ x, x ∂expMeasure ((b - d) / b)) = b / (b - d) ∧
    conditionalFractionLaw ((b - d) / b) 0 = Measure.dirac 1 ∧
    (∀ i : ℕ, 0 < i → conditionalFractionLaw ((b - d) / b) i = betaMeasure 1 i) ∧
    Tendsto (fun t ↦ MathlibExt.Probability.LinearBirthDeath.extinctionProb b d t ^ z)
      atTop (𝓝 (δ ^ z)) ∧
    (∀ α ∈ Ico (0 : ℝ) 1, μ.real (Iic α) = ∑ i ∈ Finset.Ico 1 (z + 1),
      survivorWeight z δ i * (1 - (1 - α) ^ i)) ∧
    (∀ α ∈ Ico (0 : ℝ) 1, μ.real (Iic α) = 1 - (1 - α * (1 - δ)) ^ z) ∧
    μ.real {1} = δ ^ z ∧ μ.real (Iic 1) = 1 ∧
    (∀ α ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ μ.real (Iic t))
      (z * (1 - δ) * (1 - α * (1 - δ)) ^ (z - 1)) α) ∧
    (∫ x, x ∂μ) = δ ^ z + ∫ x in 0..1, x * density z δ x ∧
    (∫ x, x ∂μ) = (1 - δ ^ (z + 1)) / ((1 - δ) * (z + 1)) ∧
    (∫ x, x ∂fractionLaw z 0) = 1 / (z + 1) ∧
    StrictMonoOn (fun e ↦ ∫ x, x ∂fractionLaw z e) (Ico (0 : ℝ) 1) ∧
    Tendsto (fun e ↦ ∫ x, x ∂fractionLaw z e) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 1) ∧
    ∀ α ∈ Ioo (0 : ℝ) 1, let q := 1 - α * (1 - δ)
      IsMaxOn (likelihood δ α) (Ioi 0) (-1 / Real.log q) ∧
      StrictMonoOn (fun e : ℝ ↦ -1 / Real.log (1 - α * (1 - e))) (Ico 0 1) ∧
      (∀ v ∈ Ioo (0 : ℝ) 1, IsMaxOn (fun t : ℝ ↦ v * (1 - v) ^ (t - 1) * likelihood δ α t)
        (Ioi 0) (-1 / (Real.log (1 - v) + Real.log q))) ∧
      Tendsto (fun v : ℝ ↦ -1 / (Real.log (1 - v) + Real.log q)) (𝓝 0) (𝓝 (-1 / Real.log q)) := by
  have hδ := death_div_birth_mem_Ico hd hdb
  have hc : d / b ∈ Icc 0 1 := ⟨hδ.1, hδ.2.le⟩
  have hr := div_pos (sub_pos.mpr hdb) (hd.trans_lt hdb)
  dsimp only
  rw [binomial_bind_conditionalFractionLaw z hc hr]
  have hmean : (∫ x, x ∂expMeasure ((b - d) / b)) = b / (b - d) := by
    rw [integral_id_expMeasure hr, inv_div]
  exact ⟨rfl, hmean, by simp [conditionalFractionLaw], fun _ ↦ conditionalFractionLaw_eq_beta hr,
    tendsto_extinctionProb_pow hd hdb z, fun _ ↦ fractionLaw_cdf_eq_binomial z hc,
    fun _ ↦ fractionLaw_cdf z hc, fractionLaw_atom z hδ.1, fractionLaw_Iic_one z hc,
    fun _ ↦ hasDerivAt_fractionLaw_cdf z hc, expectation_eq_atom_add_integral z hc,
    expectation_fractionLaw z hδ, expectation_pure_birth z, strictMonoOn_expectation hz,
    tendsto_expectation_one z, fun _ ha ↦ ⟨maximum_likelihood hδ ha, strictMonoOn_ml ha,
      fun _ ↦ maximum_a_posteriori hδ ha, tendsto_map_to_ml hδ ha⟩⟩

end Domains.Biology.CancerGenomics.PassengerMutationFraction
