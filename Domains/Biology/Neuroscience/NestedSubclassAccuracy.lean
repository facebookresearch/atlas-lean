/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import MathlibExt.Probability.Distributions.StdGaussianHyperplane


/-!
# Chance accuracy of linear discriminant analysis under nested subclasses

Independent Gaussian subclass means and fresh Gaussian test-trial noises define the
midpoint-threshold rule in the limit of many trials per subclass. Balanced class
priors and half-weighted ties give its accuracy. Gaussian sign probabilities prove
the closed form; order and limit arguments prove its dependence on ICC and subclass count.

The model definitions are:
- `WantedExt.Biology.NestedSubclassAccuracyWanted.withinVar`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.subclassVar`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.totalVar`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.icc`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.empiricalMean`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.testTrial`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.midThreshold`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.correctSetX`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.tieSetX`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.correctSetY`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.tieSetY`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.classAccuracyX`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.classAccuracyY`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.chanceAccuracy`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.closedForm`
- `WantedExt.Biology.NestedSubclassAccuracyWanted.noiseFamily`

## Main results

`WantedExt.Biology.NestedSubclassAccuracyWanted.chanceAccuracy_nestedSubclasses` gives
accuracy, strict ICC monotonicity on `[0, 1]`, the zero-ICC characterization,
strict decrease for increasing positive subclass counts, and the limit `1 / 2`.
It assumes `K ≥ 1`, equal class means, measurable independent Gaussian variables,
`0 ≤ σS`, and positive total variance; it does not require `σW > 0`.

Source: H. Jamalabadi, S. Alizadeh, M. Schönauer, C. Leibold and S. Gais,
"Multivariate classification of neuroimaging data with nested subclasses: Biased
accuracy and implications for hypothesis testing", PLoS Computational Biology (2018),
https://doi.org/10.1371/journal.pcbi.1006486.
-/

@[expose] public section

namespace WantedExt.Biology.NestedSubclassAccuracyWanted

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators

/-- Within-subclass variance `σW ^ 2` of the projected trials around their subclass mean. -/
def withinVar (σW : ℝ) : NNReal := ⟨σW ^ 2, sq_nonneg _⟩

/-- Subclass-mean variance `σS ^ 2` around the class mean. -/
def subclassVar (σS : ℝ) : NNReal := ⟨σS ^ 2, sq_nonneg _⟩

/-- Total variance `σ ^ 2 = σW ^ 2 + σS ^ 2` of a trial around its class mean. -/
def totalVar (σW σS : ℝ) : ℝ := σW ^ 2 + σS ^ 2

/-- Intraclass correlation `ρ = σS ^ 2 / σ ^ 2`, where `σ ^ 2 = σW ^ 2 + σS ^ 2`, with value `0`
when `σS = 0`. -/
noncomputable def icc (σW σS : ℝ) : ℝ := σS ^ 2 / totalVar σW σS

/-- Empirical class mean: the average of the `K` subclass means, i.e. the limit of the
class-mean estimate as the number of trials per subclass tends to infinity (the
`σW ^ 2 / N` error of the empirical means is neglected). -/
noncomputable def empiricalMean {K : ℕ} {Ω : Type*} (X : Fin K → Ω → ℝ) : Ω → ℝ :=
  fun ω => (∑ i, X i ω) / (K : ℝ)

/-- Test trial drawn from subclass `i₀`: its subclass mean plus fresh within-subclass
noise. The test trial shares its subclass mean with the training data. -/
noncomputable def testTrial {K : ℕ} {Ω : Type*} (X : Fin K → Ω → ℝ) (W : Ω → ℝ)
    (i₀ : Fin K) : Ω → ℝ :=
  fun ω => X i₀ ω + W ω

/-- Midpoint threshold `θ = (μBar + νBar) / 2` of the two empirical class means. -/
noncomputable def midThreshold {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) : Ω → ℝ :=
  fun ω => (empiricalMean X ω + empiricalMean Y ω) / 2

/-- Correct-classification event for a test trial from class `x`: the test trial lies
strictly on its own empirical mean's side of the midpoint threshold. -/
def correctSetX {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) :
    Set Ω :=
  {ω | 0 < (testTrial X W i₀ ω - midThreshold X Y ω)
    * (empiricalMean X ω - empiricalMean Y ω)}

/-- Tie event for a test trial from class `x`: the test trial is at the threshold or the
empirical means coincide. -/
def tieSetX {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) :
    Set Ω :=
  {ω | (testTrial X W i₀ ω - midThreshold X Y ω)
    * (empiricalMean X ω - empiricalMean Y ω) = 0}

/-- Correct-classification event for a test trial from class `y`: the test trial lies
strictly on its own empirical mean's side of the midpoint threshold. -/
def correctSetY {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (j₀ : Fin K) :
    Set Ω :=
  {ω | 0 < (testTrial Y W j₀ ω - midThreshold X Y ω)
    * (empiricalMean Y ω - empiricalMean X ω)}

/-- Tie event for a test trial from class `y`: the test trial is at the threshold or the
empirical means coincide. -/
def tieSetY {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (j₀ : Fin K) :
    Set Ω :=
  {ω | (testTrial Y W j₀ ω - midThreshold X Y ω)
    * (empiricalMean Y ω - empiricalMean X ω) = 0}

/-- Expected accuracy for test trials from class `x`: the probability of `correctSetX`
plus one half the probability of `tieSetX`. -/
noncomputable def classAccuracyX {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) : ℝ :=
  (P (correctSetX X Y W i₀)).toReal + (P (tieSetX X Y W i₀)).toReal / 2

/-- Expected accuracy for test trials from class `y`: the probability of `correctSetY`
plus one half the probability of `tieSetY`. -/
noncomputable def classAccuracyY {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (j₀ : Fin K) : ℝ :=
  (P (correctSetY X Y W j₀)).toReal + (P (tieSetY X Y W j₀)).toReal / 2

/-- Expected correct classification rate (CCR) with balanced class priors: the average of
the two per-class accuracies, counting ties as one half. -/
noncomputable def chanceAccuracy {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K) : ℝ :=
  (classAccuracyX P X Y Wx i₀ + classAccuracyY P X Y Wy j₀) / 2

/-- Closed-form chance accuracy as a function of the number `K` of subclasses per class
and the intraclass correlation `ρ`: `1 / 2` at `ρ = 0` and
`1 - (1 / π) * arctan √(2 * (K / ρ - 1))` otherwise. -/
noncomputable def closedForm (K : ℕ) (ρ : ℝ) : ℝ :=
  if ρ = 0 then 1 / 2 else 1 - (1 / π) * arctan √(2 * ((K : ℝ) / ρ - 1))

/-- The combined noise family: the `K` subclass means of class `x`, the `K` subclass
means of class `y`, and the within-subclass noises of the two test trials. -/
abbrev noiseFamily {K : ℕ} {Ω : Type*} (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) :
    Fin K ⊕ (Fin K ⊕ (Fin 1 ⊕ Fin 1)) → Ω → ℝ :=
  Sum.elim X (Sum.elim Y (Sum.elim (fun _ => Wx) (fun _ => Wy)))

private lemma chanceAccuracy_eq_half_of_empiricalMean_eq
    {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K)
    (hmean : empiricalMean X =ᵐ[P] empiricalMean Y) :
    chanceAccuracy P X Y Wx Wy i₀ j₀ = 1 / 2 := by
  have hx : correctSetX X Y Wx i₀ =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [hmean] with ω hω
    simp [correctSetX, hω]
  have hy : correctSetY X Y Wy j₀ =ᵐ[P] (∅ : Set Ω) := by
    filter_upwards [hmean] with ω hω
    simp [correctSetY, hω]
  have htx : tieSetX X Y Wx i₀ =ᵐ[P] (Set.univ : Set Ω) := by
    filter_upwards [hmean] with ω hω
    simp [tieSetX, hω]
  have hty : tieSetY X Y Wy j₀ =ᵐ[P] (Set.univ : Set Ω) := by
    filter_upwards [hmean] with ω hω
    simp [tieSetY, hω]
  simp [chanceAccuracy, classAccuracyX, classAccuracyY, measure_congr hx,
    measure_congr hy, measure_congr htx, measure_congr hty]

private lemma chanceAccuracy_zero_subclassVar
    {K : ℕ} (μ σW : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K)
    (hXlaw : ∀ i, HasLaw (X i) (gaussianReal μ (subclassVar 0)) P)
    (hYlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (subclassVar 0)) P) :
    chanceAccuracy P X Y Wx Wy i₀ j₀ = closedForm K (icc σW 0) := by
  have h0 : subclassVar 0 = 0 := by apply NNReal.eq; change (0 : ℝ) ^ 2 = 0; norm_num
  have hx : ∀ i, X i =ᵐ[P] fun _ => μ := fun i =>
    (show HasLaw (X i) (Measure.dirac μ) P by
      simpa only [h0, gaussianReal_zero_var] using hXlaw i).ae_eq_of_dirac
  have hy : ∀ i, Y i =ᵐ[P] fun _ => μ := fun i =>
    (show HasLaw (Y i) (Measure.dirac μ) P by
      simpa only [h0, gaussianReal_zero_var] using hYlaw i).ae_eq_of_dirac
  have hmean : empiricalMean X =ᵐ[P] empiricalMean Y := by
    filter_upwards [ae_all_iff.mpr hx, ae_all_iff.mpr hy] with ω hωx hωy
    simp only [empiricalMean]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hωx i).trans (hωy i).symm
  simpa [icc, closedForm] using
    chanceAccuracy_eq_half_of_empiricalMean_eq P X Y Wx Wy i₀ j₀ hmean

private lemma closedForm_gt_half (K : ℕ) (ρ : ℝ) (hρ : ρ ≠ 0) :
    1 / 2 < closedForm K ρ := by
  rw [closedForm, ite_eq_right hρ]
  have h := mul_lt_mul_of_pos_left
    (arctan_lt_pi_div_two (√(2 * ((K : ℝ) / ρ - 1)))) (one_div_pos.mpr pi_pos)
  have he : (1 / π) * (π / 2) = (1 / 2 : ℝ) := by field_simp
  rw [he] at h
  linarith

private lemma closedForm_strictMonoOn (K : ℕ) (hK : 1 ≤ K) :
    StrictMonoOn (closedForm K) (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hb0 : 0 < b := lt_of_le_of_lt ha.1 hab
  by_cases ha0 : a = 0
  · simpa [closedForm, ha0] using closedForm_gt_half K b hb0.ne'
  have ha0' : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hdiv : (K : ℝ) / b < (K : ℝ) / a :=
    div_lt_div_of_pos_left (by linarith) ha0' hab
  have hKb : 1 ≤ (K : ℝ) / b :=
    (le_div_iff₀ hb0).2 (show 1 * b ≤ (K : ℝ) by linarith [hb.2])
  have hsqrt := sqrt_lt_sqrt (show 0 ≤ 2 * ((K : ℝ) / b - 1) by linarith)
    (show 2 * ((K : ℝ) / b - 1) < 2 * ((K : ℝ) / a - 1) by linarith)
  have harctan := arctan_strictMono hsqrt
  have hmul := mul_lt_mul_of_pos_left harctan (one_div_pos.mpr pi_pos)
  simp only [closedForm, ite_eq_right ha0, ite_eq_right hb0.ne']
  linarith

private lemma closedForm_half_iff (K : ℕ) (ρ : ℝ) :
    closedForm K ρ = 1 / 2 ↔ ρ = 0 := by
  constructor
  · intro h
    by_contra hρ
    exact (ne_of_gt (closedForm_gt_half K ρ hρ)) h
  · intro h
    simp [closedForm, h]

private lemma closedForm_strictAnti (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (K₁ K₂ : ℕ) (hK₁ : 1 ≤ K₁) (hK : K₁ < K₂) :
    closedForm K₂ ρ < closedForm K₁ ρ := by
  have hK₁' : (1 : ℝ) ≤ K₁ := by exact_mod_cast hK₁
  have hK' : (K₁ : ℝ) < K₂ := by exact_mod_cast hK
  have hnonneg : 0 ≤ 2 * ((K₁ : ℝ) / ρ - 1) := by
    have := (le_div_iff₀ hρ.1).2 (show 1 * ρ ≤ (K₁ : ℝ) by linarith [hρ.2])
    linarith
  have hdiv := div_lt_div_of_pos_right hK' hρ.1
  have hsqrt := sqrt_lt_sqrt hnonneg
    (show 2 * ((K₁ : ℝ) / ρ - 1) < 2 * ((K₂ : ℝ) / ρ - 1) by linarith)
  have harctan := arctan_strictMono hsqrt
  have hmul := mul_lt_mul_of_pos_left harctan (one_div_pos.mpr pi_pos)
  simp only [closedForm, ite_eq_right hρ.1.ne']
  linarith

private lemma closedForm_tendsto (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun K : ℕ => closedForm K ρ) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hK : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdiv := hK.atTop_div_const hρ
  have hsub : Tendsto (fun K : ℕ => (K : ℝ) / ρ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hdiv.eventually_ge_atTop (b + 1)] with K h
    linarith
  have hmul := hsub.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hsqrt := tendsto_sqrt_atTop.comp hmul
  have harctan := (tendsto_arctan_atTop.mono_right inf_le_left).comp hsqrt
  have h : Tendsto (fun K : ℕ => 1 - (1 / π) * arctan √(2 * ((K : ℝ) / ρ - 1)))
      atTop (𝓝 (1 - (1 / π) * (π / 2))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul harctan)
  have he : 1 - (1 / π) * (π / 2) = (1 / 2 : ℝ) := by field_simp; norm_num
  simpa only [closedForm, ite_eq_right hρ.ne', he] using h

private lemma affine_family_hasLaw_pi {ι : Type*} [Fintype ι] (m s : ι → ℝ) :
    HasLaw (fun z : ι → ℝ => fun i => m i + s i * z i)
      (Measure.pi fun i => gaussianReal (m i) ⟨s i ^ 2, sq_nonneg _⟩)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine iIndepFun.hasLaw_pi (fun i => ?_)
    (iIndepFun_pi (X := fun i x => m i + s i * x) (fun i => by fun_prop))
  have h := gaussianReal_const_mul
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).hasLaw (s i)
  convert gaussianReal_const_add h (m i) using 1; simp
  congr 1

private lemma stdGaussian_product_positive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian E).real {z | 0 < inner ℝ u z * inner ℝ v z} =
      1 - arccos (inner ℝ u v) / π := by
  have hx : ∀ᵐ z ∂stdGaussian E, inner ℝ u z ≠ 0 := by
    simpa only [ae_iff, not_not] using
      MathlibExt.Probability.Distributions.StdGaussianHyperplane.stdGaussian_inner_eq_zero hu
  have hy : ∀ᵐ z ∂stdGaussian E, inner ℝ v z ≠ 0 := by
    simpa only [ae_iff, not_not] using
      MathlibExt.Probability.Distributions.StdGaussianHyperplane.stdGaussian_inner_eq_zero hv
  have he : {z | 0 < inner ℝ u z * inner ℝ v z} =ᵐ[stdGaussian E]
      {z | (0 ≤ inner ℝ u z) ≠ (0 ≤ inner ℝ v z)}ᶜ := by
    filter_upwards [hx, hy] with z hz₁ hz₂
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, ne_eq, not_not, eq_iff_iff]
    rcases lt_or_gt_of_ne hz₁ with hz₁ | hz₁ <;>
      rcases lt_or_gt_of_ne hz₂ with hz₂ | hz₂ <;>
        simp_all [mul_pos_iff, le_of_lt, not_le_of_gt, not_lt_of_ge]
  have hle : ENNReal.ofReal (arccos (inner ℝ u v) / π) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((div_le_one₀ pi_pos).2 (arccos_le_pi _))
  rw [measureReal_def, measure_congr he, prob_compl_eq_one_sub
    (MathlibExt.Probability.Distributions.StdGaussianHyperplane.measurableSet_sign_ne
      (by fun_prop) (by fun_prop)),
    MathlibExt.Probability.Distributions.StdGaussianHyperplane.stdGaussian_sign_ne hu hv,
    ENNReal.toReal_sub_of_le hle (by simp)]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal (div_nonneg (arccos_nonneg _) pi_pos.le)]

private abbrev NoiseIndex (K : ℕ) := Fin K ⊕ (Fin K ⊕ (Fin 1 ⊕ Fin 1))

private noncomputable def contrastA (K : ℕ) (σW σS : ℝ) (i₀ : Fin K) :
    EuclideanSpace ℝ (NoiseIndex K) :=
  WithLp.toLp 2 <| Sum.elim
    (fun i => (if i = i₀ then σS else 0) - σS / (2 * K))
    (Sum.elim (fun _ => -σS / (2 * K)) (Sum.elim (fun _ => σW) (fun _ => 0)))

private noncomputable def contrastB (K : ℕ) (σS : ℝ) :
    EuclideanSpace ℝ (NoiseIndex K) :=
  WithLp.toLp 2 <| Sum.elim (fun _ => σS / K)
    (Sum.elim (fun _ => -σS / K) (Sum.elim (fun _ => 0) (fun _ => 0)))

private lemma contrastA_norm_sq (K : ℕ) (hK : 1 ≤ K) (σW σS : ℝ) (i₀ : Fin K) :
    ‖contrastA K σW σS i₀‖ ^ 2 = σW ^ 2 + σS ^ 2 - σS ^ 2 / (2 * K) := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK))
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [contrastA, PiLp.toLp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have he (i : Fin K) : ((if i = i₀ then σS else 0) - σS / (2 * K)) ^ 2 =
      (if i = i₀ then σS ^ 2 - σS ^ 2 / K else 0) + (σS / (2 * K)) ^ 2 := by
    split_ifs <;> field_simp <;> ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma contrastB_norm_sq (K : ℕ) (hK : 1 ≤ K) (σS : ℝ) :
    ‖contrastB K σS‖ ^ 2 = 2 * σS ^ 2 / K := by
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK))
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [contrastB, PiLp.toLp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma contrast_inner (K : ℕ) (hK : 1 ≤ K) (σW σS : ℝ) (i₀ : Fin K) :
    inner ℝ (contrastA K σW σS i₀) (contrastB K σS) = σS ^ 2 / K := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK))
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, contrastA, contrastB, WithLp.ofLp_toLp,
    Pi.star_apply, star_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp_rw [mul_sub]
  simp only [mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

private lemma contrast_angle (K : ℕ) (hK : 1 ≤ K) (σW σS : ℝ) (hS : 0 < σS)
    (i₀ : Fin K) :
    arccos (inner ℝ (contrastA K σW σS i₀) (contrastB K σS) /
      (‖contrastA K σW σS i₀‖ * ‖contrastB K σS‖)) =
        arctan √(2 * ((K : ℝ) / icc σW σS - 1)) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hs : 0 < σS ^ 2 := sq_pos_of_pos hS
  have hTot : 0 < totalVar σW σS := by dsimp [totalVar]; positivity
  have hdiv : σS ^ 2 / (2 * K) ≤ σS ^ 2 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K : ℝ))).2
    nlinarith
  have ha : 0 < ‖contrastA K σW σS i₀‖ := by
    have hn := contrastA_norm_sq K hK σW σS i₀
    nlinarith [norm_nonneg (contrastA K σW σS i₀), sq_nonneg σW]
  have hb : 0 < ‖contrastB K σS‖ := by
    have hn := contrastB_norm_sq K hK σS
    have hp : 0 < 2 * σS ^ 2 / K := by positivity
    nlinarith [norm_nonneg (contrastB K σS)]
  let r := inner ℝ (contrastA K σW σS i₀) (contrastB K σS) /
    (‖contrastA K σW σS i₀‖ * ‖contrastB K σS‖)
  have hr : 0 < r := by dsimp [r]; rw [contrast_inner K hK]; positivity
  have hr1 : r ≤ 1 := by
    exact (div_le_one₀ (mul_pos ha hb)).2 (real_inner_le_norm _ _)
  have hn : 0 ≤ 1 - r ^ 2 := by nlinarith
  rw [arccos_eq_arctan hr]
  congr 1
  have hρ : 0 < icc σW σS := by dsimp [icc]; positivity
  have hρ1 : icc σW σS ≤ 1 := by
    rw [icc, div_le_one₀ hTot]
    dsimp [totalVar]
    nlinarith [sq_nonneg σW]
  have ht : 0 ≤ 2 * ((K : ℝ) / icc σW σS - 1) := by
    have hh := (le_div_iff₀ hρ).2 (show 1 * icc σW σS ≤ (K : ℝ) by linarith)
    linarith
  symm
  apply (sqrt_eq_iff_mul_self_eq ht (div_nonneg (sqrt_nonneg _) hr.le)).2
  rw [← sq, div_pow, sq_sqrt hn]
  dsimp [r]
  rw [div_pow, mul_pow, contrastA_norm_sq K hK, contrastB_norm_sq K hK,
    contrast_inner K hK]
  dsimp [icc, totalVar]
  have hD : 0 < (K : ℝ) * σW ^ 2 * 2 + (K : ℝ) * σS ^ 2 * 2 - σS ^ 2 := by
    nlinarith [sq_nonneg σW]
  field_simp [hKpos.ne', hS.ne']
  ring_nf
  have hd := mul_inv_cancel₀ hD.ne'
  linear_combination (σS ^ 2) * hd

private lemma stdGaussian_product_accuracy {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a b : E) (ha : 0 < ‖a‖) (hb : 0 < ‖b‖) :
    (stdGaussian E).real {z | 0 < inner ℝ a z * inner ℝ b z} +
      (stdGaussian E).real {z | inner ℝ a z * inner ℝ b z = 0} / 2 =
        1 - arccos (inner ℝ a b / (‖a‖ * ‖b‖)) / π := by
  let u := ‖a‖⁻¹ • a
  let v := ‖b‖⁻¹ • b
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, ha.ne']
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, hb.ne']
  have hu0 : ∀ᵐ z ∂stdGaussian E, inner ℝ u z ≠ 0 := by
    simpa only [ae_iff, not_not] using
      MathlibExt.Probability.Distributions.StdGaussianHyperplane.stdGaussian_inner_eq_zero hu
  have hv0 : ∀ᵐ z ∂stdGaussian E, inner ℝ v z ≠ 0 := by
    simpa only [ae_iff, not_not] using
      MathlibExt.Probability.Distributions.StdGaussianHyperplane.stdGaussian_inner_eq_zero hv
  have hnz : ∀ᵐ z ∂stdGaussian E, inner ℝ a z * inner ℝ b z ≠ 0 := by
    filter_upwards [hu0, hv0] with z huz hvz
    exact mul_ne_zero (fun h => huz (by simp [u, real_inner_smul_left, h]))
      (fun h => hvz (by simp [v, real_inner_smul_left, h]))
  have hz : (stdGaussian E) {z | inner ℝ a z * inner ℝ b z = 0} = 0 := by
    simpa only [ae_iff, not_not] using hnz
  have he : {z | 0 < inner ℝ u z * inner ℝ v z} =
      {z | 0 < inner ℝ a z * inner ℝ b z} := by
    ext z
    simp only [Set.mem_ofPred_eq, u, v, real_inner_smul_left]
    rw [show ‖a‖⁻¹ * inner ℝ a z * (‖b‖⁻¹ * inner ℝ b z) =
      (‖a‖⁻¹ * ‖b‖⁻¹) * (inner ℝ a z * inner ℝ b z) by ring]
    exact mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr ha) (inv_pos.mpr hb))
  have hi : inner ℝ u v = inner ℝ a b / (‖a‖ * ‖b‖) := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right, div_eq_mul_inv, mul_inv]
    ring
  have h := stdGaussian_product_positive hu hv
  rw [he, hi] at h
  simpa only [measureReal_def, hz, ENNReal.toReal_zero, zero_div, add_zero] using h

private noncomputable def modelX (K : ℕ) (μ σS : ℝ)
    (i : Fin K) (z : EuclideanSpace ℝ (NoiseIndex K)) : ℝ := μ + σS * z (Sum.inl i)

private noncomputable def modelY (K : ℕ) (μ σS : ℝ)
    (i : Fin K) (z : EuclideanSpace ℝ (NoiseIndex K)) : ℝ :=
  μ + σS * z (Sum.inr (Sum.inl i))

private noncomputable def modelW (K : ℕ) (σW : ℝ)
    (z : EuclideanSpace ℝ (NoiseIndex K)) : ℝ :=
  σW * z (Sum.inr (Sum.inr (Sum.inl 0)))

private lemma model_contrasts (K : ℕ) (hK : 1 ≤ K) (μ σW σS : ℝ) (i₀ : Fin K)
    (z : EuclideanSpace ℝ (NoiseIndex K)) :
    testTrial (modelX K μ σS) (modelW K σW) i₀ z -
      midThreshold (modelX K μ σS) (modelY K μ σS) z =
        inner ℝ (contrastA K σW σS i₀) z ∧
    empiricalMean (modelX K μ σS) z - empiricalMean (modelY K μ σS) z =
      inner ℝ (contrastB K σS) z := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by exact_mod_cast hK))
  simp only [testTrial, midThreshold, empiricalMean, modelX, modelY, modelW,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, contrastA, contrastB,
    Pi.star_apply, star_trivial, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  simp only [mul_sub, mul_ite, mul_zero]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Fin.sum_univ_one]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  constructor <;> field_simp <;> ring

private lemma classAccuracyX_from_joint {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure (NoiseIndex K → ℝ))
    (F : Ω → NoiseIndex K → ℝ) (hF : HasLaw F ν P) (i₀ : Fin K) :
    classAccuracyX P (fun i ω => F ω (Sum.inl i))
      (fun i ω => F ω (Sum.inr (Sum.inl i)))
      (fun ω => F ω (Sum.inr (Sum.inr (Sum.inl 0)))) i₀ =
    classAccuracyX ν (fun i z => z (Sum.inl i))
      (fun i z => z (Sum.inr (Sum.inl i)))
      (fun z => z (Sum.inr (Sum.inr (Sum.inl 0)))) i₀ := by
  let x : Fin K → (NoiseIndex K → ℝ) → ℝ := fun i z => z (Sum.inl i)
  let y : Fin K → (NoiseIndex K → ℝ) → ℝ := fun i z => z (Sum.inr (Sum.inl i))
  let w : (NoiseIndex K → ℝ) → ℝ := fun z => z (Sum.inr (Sum.inr (Sum.inl 0)))
  let f : (NoiseIndex K → ℝ) → ℝ := fun z =>
    (testTrial x w i₀ z - midThreshold x y z) * (empiricalMean x z - empiricalMean y z)
  have hf : Measurable f := by
    dsimp [f, x, y, w, testTrial, midThreshold, empiricalMean]
    fun_prop
  have hx := hF.measure_eq (p := fun z => 0 < f z) (measurableSet_lt measurable_const hf)
  have ht := hF.measure_eq (p := fun z => f z = 0) (measurableSet_eq_fun hf measurable_const)
  exact congrArg₂ (fun a b : ENNReal => a.toReal + b.toReal / 2) hx ht

private def familyMean (K : ℕ) (μ : ℝ) : NoiseIndex K → ℝ :=
  Sum.elim (fun _ => μ) (Sum.elim (fun _ => μ) (Sum.elim (fun _ => 0) (fun _ => 0)))

private def familyScale (K : ℕ) (σW σS : ℝ) : NoiseIndex K → ℝ :=
  Sum.elim (fun _ => σS)
    (Sum.elim (fun _ => σS) (Sum.elim (fun _ => σW) (fun _ => σW)))

private noncomputable def familyLaw (K : ℕ) (μ σW σS : ℝ) : Measure (NoiseIndex K → ℝ) :=
  Measure.pi fun i => gaussianReal (familyMean K μ i)
    (NNReal.mk (familyScale K σW σS i ^ 2) (sq_nonneg _))

private lemma model_hasLaw (K : ℕ) (μ σW σS : ℝ) :
    HasLaw (fun z : EuclideanSpace ℝ (NoiseIndex K) =>
      fun i => familyMean K μ i + familyScale K σW σS i * z i)
      (familyLaw K μ σW σS) (stdGaussian (EuclideanSpace ℝ (NoiseIndex K))) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (affine_family_hasLaw_pi (familyMean K μ) (familyScale K σW σS)).map_eq

private lemma noiseFamily_hasLaw {K : ℕ} (μ σW σS : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ)
    (hXlaw : ∀ i, HasLaw (X i) (gaussianReal μ (subclassVar σS)) P)
    (hYlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (subclassVar σS)) P)
    (hWxlaw : HasLaw Wx (gaussianReal 0 (withinVar σW)) P)
    (hWylaw : HasLaw Wy (gaussianReal 0 (withinVar σW)) P)
    (hindep : iIndepFun (noiseFamily X Y Wx Wy) P) :
    HasLaw (fun ω i => noiseFamily X Y Wx Wy i ω) (familyLaw K μ σW σS) P := by
  refine iIndepFun.hasLaw_pi (fun i => ?_) hindep
  rcases i with i | i
  · convert hXlaw i using 1 <;> rfl
  · rcases i with i | i
    · convert hYlaw i using 1 <;> rfl
    · rcases i with i | i
      · convert hWxlaw using 1 <;> rfl
      · convert hWylaw using 1 <;> rfl

private lemma model_classAccuracyX (K : ℕ) (hK : 1 ≤ K) (μ σW σS : ℝ)
    (hS : 0 < σS) (i₀ : Fin K) :
    classAccuracyX (stdGaussian (EuclideanSpace ℝ (NoiseIndex K)))
      (modelX K μ σS) (modelY K μ σS) (modelW K σW) i₀ = closedForm K (icc σW σS) := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hs : 0 < σS ^ 2 := sq_pos_of_pos hS
  have hdiv : σS ^ 2 / (2 * K) ≤ σS ^ 2 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K : ℝ))).2
    nlinarith
  have ha : 0 < ‖contrastA K σW σS i₀‖ := by
    have hn := contrastA_norm_sq K hK σW σS i₀
    nlinarith [norm_nonneg (contrastA K σW σS i₀), sq_nonneg σW]
  have hb : 0 < ‖contrastB K σS‖ := by
    have hn := contrastB_norm_sq K hK σS
    have hp : 0 < 2 * σS ^ 2 / K := by positivity
    nlinarith [norm_nonneg (contrastB K σS)]
  have hρ : icc σW σS ≠ 0 := ne_of_gt (by dsimp [icc, totalVar]; positivity)
  have hc : correctSetX (modelX K μ σS) (modelY K μ σS) (modelW K σW) i₀ =
      {z | 0 < inner ℝ (contrastA K σW σS i₀) z * inner ℝ (contrastB K σS) z} := by
    ext z
    simp only [correctSetX, Set.mem_ofPred_eq, (model_contrasts K hK μ σW σS i₀ z).1,
      (model_contrasts K hK μ σW σS i₀ z).2]
  have ht : tieSetX (modelX K μ σS) (modelY K μ σS) (modelW K σW) i₀ =
      {z | inner ℝ (contrastA K σW σS i₀) z * inner ℝ (contrastB K σS) z = 0} := by
    ext z
    simp only [tieSetX, Set.mem_ofPred_eq, (model_contrasts K hK μ σW σS i₀ z).1,
      (model_contrasts K hK μ σW σS i₀ z).2]
  rw [classAccuracyX, hc, ht, ← measureReal_def, ← measureReal_def,
    stdGaussian_product_accuracy _ _ ha hb, contrast_angle K hK σW σS hS i₀,
    closedForm, ite_eq_right hρ]
  ring

private lemma classAccuracyX_gaussian {K : ℕ} (hK : 1 ≤ K) (μ σW σS : ℝ)
    (hS : 0 < σS) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ : Fin K)
    (hXlaw : ∀ i, HasLaw (X i) (gaussianReal μ (subclassVar σS)) P)
    (hYlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (subclassVar σS)) P)
    (hWxlaw : HasLaw Wx (gaussianReal 0 (withinVar σW)) P)
    (hWylaw : HasLaw Wy (gaussianReal 0 (withinVar σW)) P)
    (hindep : iIndepFun (noiseFamily X Y Wx Wy) P) :
    classAccuracyX P X Y Wx i₀ = closedForm K (icc σW σS) := by
  have hF := noiseFamily_hasLaw μ σW σS P X Y Wx Wy hXlaw hYlaw hWxlaw hWylaw hindep
  have hx := classAccuracyX_from_joint P (familyLaw K μ σW σS)
    (fun ω i => noiseFamily X Y Wx Wy i ω) hF i₀
  have hm := classAccuracyX_from_joint (stdGaussian (EuclideanSpace ℝ (NoiseIndex K)))
    (familyLaw K μ σW σS) _ (model_hasLaw K μ σW σS) i₀
  simp only [noiseFamily, Sum.elim_inl, Sum.elim_inr] at hx
  simp only [familyMean, familyScale, Sum.elim_inl, Sum.elim_inr, zero_add] at hm
  exact hx.trans (hm.symm.trans (model_classAccuracyX K hK μ σW σS hS i₀))

private def swapIndex (K : ℕ) : NoiseIndex K → NoiseIndex K :=
  Sum.elim (fun i => Sum.inr (Sum.inl i))
    (Sum.elim Sum.inl (Sum.elim (fun i => Sum.inr (Sum.inr (Sum.inr i)))
      (fun i => Sum.inr (Sum.inr (Sum.inl i)))))

private lemma swapIndex_involutive (K : ℕ) : Function.Involutive (swapIndex K) := by
  intro i
  rcases i with i | i
  · rfl
  · rcases i with i | i
    · rfl
    · rcases i with i | i <;> rfl

private lemma swapped_indep {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ)
    (h : iIndepFun (noiseFamily X Y Wx Wy) P) :
    iIndepFun (noiseFamily Y X Wy Wx) P := by
  have hs := h.precomp (swapIndex_involutive K).injective
  have he : (fun i => noiseFamily X Y Wx Wy (swapIndex K i)) = noiseFamily Y X Wy Wx := by
    funext i
    rcases i with i | i
    · rfl
    · rcases i with i | i
      · rfl
      · rcases i with i | i <;> rfl
  rwa [he] at hs

private lemma classAccuracyY_eq_swapped {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Fin K → Ω → ℝ) (W : Ω → ℝ) (i₀ : Fin K) :
    classAccuracyY P X Y W i₀ = classAccuracyX P Y X W i₀ := by
  simp only [classAccuracyX, classAccuracyY, correctSetX, correctSetY, tieSetX, tieSetY,
    midThreshold, add_comm (empiricalMean X _) (empiricalMean Y _)]

private lemma chanceAccuracy_positive_subclassVar {K : ℕ} (hK : 1 ≤ K) (μ σW σS : ℝ)
    (hS : 0 < σS) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K)
    (hXlaw : ∀ i, HasLaw (X i) (gaussianReal μ (subclassVar σS)) P)
    (hYlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (subclassVar σS)) P)
    (hWxlaw : HasLaw Wx (gaussianReal 0 (withinVar σW)) P)
    (hWylaw : HasLaw Wy (gaussianReal 0 (withinVar σW)) P)
    (hindep : iIndepFun (noiseFamily X Y Wx Wy) P) :
    chanceAccuracy P X Y Wx Wy i₀ j₀ = closedForm K (icc σW σS) := by
  have hx := classAccuracyX_gaussian hK μ σW σS hS P X Y Wx Wy i₀
    hXlaw hYlaw hWxlaw hWylaw hindep
  have hy := classAccuracyX_gaussian hK μ σW σS hS P Y X Wy Wx j₀
    hYlaw hXlaw hWylaw hWxlaw (swapped_indep P X Y Wx Wy hindep)
  rw [chanceAccuracy, classAccuracyY_eq_swapped, hx, hy]
  ring

/-- **Chance accuracy of LDA under nested subclasses** (Jamalabadi et al. 2018,
Corollary 1, Eq. 1; Appendix A, Theorem 1). With `K ≥ 1` subclasses per class, no class
effect (both class means equal `μ`), and the empirical class means taken as the
averages of the subclass means (limit of many trials per subclass), with independent
Gaussian subclass means `N(μ, σS ^ 2)` and test-trial noises `N(0, σW ^ 2)`, independent of
them, the expected
correct classification rate of the midpoint-threshold rule with balanced class priors
and ties counted as one half is `closedForm K ρ`, i.e. `1 / 2` at `ρ = 0` and
`1 - (1 / π) * arctan √(2 * (K / ρ - 1))` for positive `ρ`, depending only on `K` and
the intraclass correlation `ρ`. The hypotheses `0 ≤ σS` and `0 < σW ^ 2 + σS ^ 2`
include the zero-ICC case with positive total variance. Moreover `closedForm K` is
strictly increasing in `ρ` on `[0, 1]`, equals `1 / 2` only at `ρ = 0`, strictly
decreases in positive integer `K` for each `ρ ∈ (0, 1]`, and tends to `1 / 2` as
`K → ∞`. The formula is not exact for finite trials per subclass.

Source: H. Jamalabadi, S. Alizadeh, M. Schönauer, C. Leibold and S. Gais,
"Multivariate classification of neuroimaging data with nested subclasses: Biased
accuracy and implications for hypothesis testing", PLoS Computational Biology (2018),
https://doi.org/10.1371/journal.pcbi.1006486. -/
public theorem chanceAccuracy_nestedSubclasses
    (K : ℕ) (hK : 1 ≤ K) (μ σW σS : ℝ) (hS : 0 ≤ σS)
    (hTot : 0 < totalVar σW σS)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Fin K → Ω → ℝ) (Wx Wy : Ω → ℝ) (i₀ j₀ : Fin K)
    (hXmeas : ∀ i, Measurable (X i)) (hYmeas : ∀ i, Measurable (Y i))
    (hWxmeas : Measurable Wx) (hWymeas : Measurable Wy)
    (hXlaw : ∀ i, HasLaw (X i) (gaussianReal μ (subclassVar σS)) P)
    (hYlaw : ∀ i, HasLaw (Y i) (gaussianReal μ (subclassVar σS)) P)
    (hWxlaw : HasLaw Wx (gaussianReal 0 (withinVar σW)) P)
    (hWylaw : HasLaw Wy (gaussianReal 0 (withinVar σW)) P)
    (hindep : iIndepFun (noiseFamily X Y Wx Wy) P) :
    chanceAccuracy P X Y Wx Wy i₀ j₀ = closedForm K (icc σW σS)
    ∧ StrictMonoOn (closedForm K) (Set.Icc (0 : ℝ) 1)
    ∧ (∀ ρ ∈ Set.Icc (0 : ℝ) 1, closedForm K ρ = 1 / 2 ↔ ρ = 0)
    ∧ (∀ ρ ∈ Set.Ioc (0 : ℝ) 1, ∀ K₁ K₂ : ℕ, 1 ≤ K₁ → K₁ < K₂ →
        closedForm K₂ ρ < closedForm K₁ ρ)
    ∧ (∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
        Tendsto (fun K' : ℕ => closedForm K' ρ) atTop (𝓝 (1 / 2 : ℝ)))
    := by
  have hx (i) : HasLaw (X i) (gaussianReal μ (subclassVar σS)) P :=
    ⟨(hXmeas i).aemeasurable, (hXlaw i).map_eq⟩
  have hy (i) : HasLaw (Y i) (gaussianReal μ (subclassVar σS)) P :=
    ⟨(hYmeas i).aemeasurable, (hYlaw i).map_eq⟩
  have hwx : HasLaw Wx (gaussianReal 0 (withinVar σW)) P :=
    ⟨hWxmeas.aemeasurable, hWxlaw.map_eq⟩
  have hwy : HasLaw Wy (gaussianReal 0 (withinVar σW)) P :=
    ⟨hWymeas.aemeasurable, hWylaw.map_eq⟩
  refine ⟨?_, closedForm_strictMonoOn K hK, ?_, ?_, ?_⟩
  · by_cases hρ : icc σW σS = 0
    · have hs0 : σS = 0 := by
        have hsq : σS ^ 2 = 0 :=
          (div_eq_zero_iff.mp hρ).resolve_right hTot.ne'
        exact sq_eq_zero_iff.mp hsq
      subst σS
      exact chanceAccuracy_zero_subclassVar μ σW P X Y Wx Wy i₀ j₀ hx hy
    · have hs0 : σS ≠ 0 := fun hs => hρ (by simp [icc, hs])
      exact chanceAccuracy_positive_subclassVar hK μ σW σS
        (lt_of_le_of_ne hS (Ne.symm hs0)) P X Y Wx Wy i₀ j₀ hx hy hwx hwy hindep
  · intro ρ hρ
    exact closedForm_half_iff K ρ
  · exact fun ρ hρ K₁ K₂ hK₁ hK₂ => closedForm_strictAnti ρ hρ K₁ K₂ hK₁ hK₂
  · exact fun ρ hρ => closedForm_tendsto ρ hρ.1

end WantedExt.Biology.NestedSubclassAccuracyWanted
