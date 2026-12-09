/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import MathlibExt.Probability.Distributions.GaussianCdf
import MathlibExt.Probability.Statistics.GaussianSelection
import MathlibExt.Probability.LindebergFeller
import MathlibExt.Probability.Statistics.Slutsky
import Domains.Biology.StatisticalGenetics.AssociationTests.LiabilityThresholdCovariates


/-!
# Liability threshold score test with fixed clinical covariates

Defines null posterior residual means, the prospective log-likelihood, Pearson sample correlation,
and the LT variance estimator. The score theorem gives case probabilities, the derivative at zero,
conditional residual means, and mean-zero residuals and scores under the fixed-design null law.
It identifies the normalized squared score with sample size times squared correlation when both
centered sums of squares are positive. For independent individuals within each row, positive total
variance, the Lindeberg condition, and consistency of the variance estimator relative to total
variance imply a chi-square limit; independence between rows is not required.

## References

* N. Zaitlen, S. Lindström, B. Pasaniuc et al., "Informed conditioning on clinical
  covariates increases power in case-control association studies", PLoS Genetics 8 (2012),
  e1003032, Methods "Association test using posterior mean value of underlying quantitative
  trait" and Results "False-positive rate and correct null distribution",
  https://doi.org/10.1371/journal.pgen.1003032.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (caseInd)
open MathlibExt.Probability.FiniteProbability (sampleMean sxy)
open Domains.Biology.StatisticalGenetics.LiabilityThresholdCovariates

namespace WantedExt.Biology.LiabilityThresholdScoreWanted

/-- Null posterior residual mean for case status `z = 1` or control status `z = 0`. -/
noncomputable def posteriorResidual (μ z : ℝ) : ℝ :=
  z * gaussianPDFReal 0 1 μ / cdf (gaussianReal 0 1) μ -
    (1 - z) * gaussianPDFReal 0 1 μ / (1 - cdf (gaussianReal 0 1) μ)

/-- For a measurable residual `e` with the standard normal law under a probability measure `P`,
covariate effects `c`, population means `tbar`, covariate values `t` and an affine term `m`, put
`μ = ∑ j, c j * (t j - tbar j) + m` and let `z = caseInd (μ + e) 0` be the case indicator. At every
outcome `ω`, `posteriorResidual μ (z ω)` is the mean of `e` under `P` conditioned on `{z = z ω}`. -/
theorem posteriorResidual_eq_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → ℝ) (hem : Measurable e)
    (he : HasLaw e (gaussianReal 0 1) P) {ι : Type*} [Fintype ι]
    (c tbar t : ι → ℝ) (m : ℝ) :
    let μ := ∑ j, c j * (t j - tbar j) + m
    let z := caseInd (fun ω => μ + e ω) 0
    ∀ ω, posteriorResidual μ (z ω) = ∫ x, e x ∂P[|{x | z x = z ω}] := by
  classical
  dsimp only
  obtain ⟨_, _, _, hcase, hcontrol, _, _⟩ :=
    posterior_mean_residual_liability hem he c tbar t m
  intro ω
  by_cases hz : caseInd (fun x => (∑ j, c j * (t j - tbar j) + m) + e x) 0 ω = 1
  · rw [hz]
    simpa [posteriorResidual] using hcase.symm
  · have hz0 : caseInd (fun x => (∑ j, c j * (t j - tbar j) + m) + e x) 0 ω = 0 := by
      simp only [caseInd, Set.indicator_apply] at hz ⊢
      split_ifs at hz ⊢ <;> simp_all
    rw [hz0]
    simpa [posteriorResidual, neg_div] using hcontrol.symm

/-- Prospective Bernoulli log-likelihood, holding covariate effects and the affine term fixed. -/
noncomputable def logLikelihood {α : Type*} [Fintype α]
    (μ g z : α → ℝ) (γ : ℝ) : ℝ :=
  ∑ i, (z i * Real.log (cdf (gaussianReal 0 1) (μ i + γ * g i)) +
    (1 - z i) * Real.log (1 - cdf (gaussianReal 0 1) (μ i + γ * g i)))

/-- Pearson sample correlation, using the existing centered sums of products. -/
noncomputable def sampleCorrelation {α : Type*} [Fintype α] (x y : α → ℝ) : ℝ :=
  sxy x y / Real.sqrt (sxy x x * sxy y y)

/-- The LT variance estimator `sxy g g * sxy r r / n`: the product of the centred sums of squares of
`g` and `r`, divided by the sample size `n = Fintype.card α`. -/
noncomputable def ltVarianceEstimator {α : Type*} [Fintype α] (g r : α → ℝ) : ℝ :=
  sxy g g * sxy r r / Fintype.card α

private lemma residual_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : ℝ)
    (e : Ω → ℝ) (hem : Measurable e) :
    Measurable (fun ω => posteriorResidual μ (caseInd (fun x => μ + e x) 0 ω)) := by
  have hz : Measurable (caseInd (fun x => μ + e x) 0) :=
    measurable_const.indicator (measurableSet_le measurable_const (measurable_const.add hem))
  unfold posteriorResidual
  fun_prop

private lemma residual_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : ℝ)
    (e : Ω → ℝ) (hem : Measurable e) :
    MemLp (fun ω => posteriorResidual μ (caseInd (fun x => μ + e x) 0 ω)) 2 P := by
  apply MemLp.of_bound (residual_measurable μ e hem).aestronglyMeasurable
    (|gaussianPDFReal 0 1 μ / cdf (gaussianReal 0 1) μ| +
      |gaussianPDFReal 0 1 μ / (1 - cdf (gaussianReal 0 1) μ)|)
  filter_upwards [] with ω
  by_cases h : 0 ≤ μ + e ω
  · simp only [posteriorResidual, caseInd, Set.indicator_apply, Set.mem_ofPred_eq, h,
      ite_true, one_mul, sub_self, zero_mul, zero_div, sub_zero, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · simp only [posteriorResidual, caseInd, Set.indicator_apply, Set.mem_ofPred_eq, h,
      ite_false, zero_mul, sub_zero, one_mul, zero_div, zero_sub, Real.norm_eq_abs, abs_neg]
    exact le_add_of_nonneg_left (abs_nonneg _)

private lemma residual_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : ℝ)
    (e : Ω → ℝ) (hem : Measurable e) (he : HasLaw e (gaussianReal 0 1) P) :
    ∫ ω, posteriorResidual μ (caseInd (fun x => μ + e x) 0 ω) ∂P = 0 := by
  classical
  obtain ⟨hc, ht, hp, _⟩ :=
    posterior_mean_residual_liability hem he (fun _ : Fin 0 => 0)
      (fun _ => 0) (fun _ => 0) μ
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hc ht hp
  let S := {ω | 0 ≤ μ + e ω}
  have hs : MeasurableSet S := measurableSet_le measurable_const (measurable_const.add hem)
  have hS : S = {ω | caseInd (fun x => μ + e x) 0 ω = 1} := by
    ext ω
    simp [S, caseInd, Set.indicator_apply]
  have hSc : Sᶜ = {ω | caseInd (fun x => μ + e x) 0 ω = 0} := by
    ext ω
    simp [S, caseInd, Set.indicator_apply]
  have hfun : (fun ω => posteriorResidual μ (caseInd (fun x => μ + e x) 0 ω)) =
      fun ω => S.indicator (fun _ => gaussianPDFReal 0 1 μ / cdf (gaussianReal 0 1) μ) ω +
        Sᶜ.indicator (fun _ => -(gaussianPDFReal 0 1 μ / (1 - cdf (gaussianReal 0 1) μ))) ω := by
    funext ω
    by_cases h : 0 ≤ μ + e ω <;> simp [posteriorResidual, caseInd, S, h]
  rw [hfun, integral_add ((integrable_const _).indicator hs)
    ((integrable_const _).indicator hs.compl), integral_indicator_const _ hs,
    integral_indicator_const _ hs.compl, hSc, hS, hc, ht]
  simp only [smul_eq_mul]
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']
  ring

private lemma likelihood_derivative {α : Type*} [Fintype α] (μ g z : α → ℝ) :
    HasDerivAt (logLikelihood μ g z) (∑ i, g i * posteriorResidual (μ i) (z i)) 0 := by
  classical
  have hd (i : α) : HasDerivAt
      (fun γ => z i * Real.log (cdf (gaussianReal 0 1) (μ i + γ * g i)) +
        (1 - z i) * Real.log (1 - cdf (gaussianReal 0 1) (μ i + γ * g i)))
      (g i * posteriorResidual (μ i) (z i)) 0 := by
    have hp := gaussianUpperTail_mem_Ioo (-(μ i))
    simp only [neg_neg] at hp
    have ha : HasDerivAt (fun γ : ℝ => μ i + γ * g i) (g i) 0 := by
      convert! ((hasDerivAt_id (0 : ℝ)).mul_const (g i)).const_add (μ i) using 1; simp
    have h : HasDerivAt (fun γ => cdf (gaussianReal 0 1) (μ i + γ * g i))
        (gaussianPDFReal 0 1 (μ i) * g i) 0 := by
      convert! (hasDerivAt_stdNormal_cdf (μ i + 0 * g i)).comp 0 ha using 1; simp
    apply HasDerivAt.congr_deriv
      ((h.log (by simpa only [zero_mul, add_zero] using hp.1.ne')).const_mul (z i) |>.add
        (((hasDerivAt_const 0 1).sub h).log
          (by simpa only [Pi.sub_apply, zero_mul, add_zero] using (sub_pos.mpr hp.2).ne')
            |>.const_mul (1 - z i)))
    simp only [posteriorResidual, zero_sub, Pi.sub_apply, zero_mul, add_zero]
    ring
  exact HasDerivAt.fun_sum fun i _ => hd i

private lemma statistic_identity {α : Type*} [Fintype α] (g r : α → ℝ)
    (hcenter : ∑ i, g i = 0) (hg : 0 < sxy g g) (hr : 0 < sxy r r) :
    (∑ i, g i * r i) ^ 2 / ltVarianceEstimator g r =
      Fintype.card α * sampleCorrelation g r ^ 2 := by
  have hm : sampleMean g = 0 := by
    simp [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div, hcenter]
  have hu : sxy g r = ∑ i, g i * r i := by
    simp [MathlibExt.Probability.FiniteProbability.sxy_eq_sum_mul_sub, hm]
  rw [ltVarianceEstimator, sampleCorrelation, div_pow, Real.sq_sqrt (mul_pos hg hr).le, hu]
  rw [div_div_eq_mul_div]
  ring

private lemma normalized_array_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : (n : ℕ) → Fin (n + 2) → Ω → ℝ)
    (hm : ∀ n i, Measurable (f n i))
    (hi : ∀ n i, MemLp (f n i) 2 P)
    (hz : ∀ n i, ∫ ω, f n i ω ∂P = 0)
    (hind : ∀ n, iIndepFun (f n) P)
    (V : ℕ → ℝ) (hvar : ∀ n, V n = ∑ i, variance (f n i) P)
    (hV : ∀ n, 0 < V n)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (∑ i, ∫ ω, if δ * Real.sqrt (V n) < |f n i ω|
        then (f n i ω) ^ 2 else 0 ∂P) / V n) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => (∑ i, f n i ω) / Real.sqrt (V n)) atTop
      (id : ℝ → ℝ) (fun _ => P) (gaussianReal 0 1) := by
  classical
  let X := fun N k ω => if h : k < N ∧ 2 ≤ N then
    f (N - 2) ⟨k, by omega⟩ ω / Real.sqrt (V (N - 2)) else 0
  have hXm : ∀ N k, Measurable (X N k) := by
    intro N k
    by_cases h : k < N ∧ 2 ≤ N
    · simpa only [X, dite_eq_left h] using (hm (N - 2) ⟨k, by omega⟩).div_const _
    · simp only [X, dite_eq_right h]
      exact measurable_const
  have hXz : ∀ N k, ∫ ω, X N k ω ∂P = 0 := by
    intro N k
    by_cases h : k < N ∧ 2 ≤ N
    · simp only [X, dite_eq_left h, integral_div, hz, zero_div]
    · simp only [X, dite_eq_right h, integral_zero]
  have hXi : ∀ N k, Integrable (fun ω => (X N k ω) ^ 2) P := by
    intro N k
    by_cases h : k < N ∧ 2 ≤ N
    · simpa only [X, dite_eq_left h, div_eq_inv_mul] using
        ((hi (N - 2) ⟨k, by omega⟩).const_mul (Real.sqrt (V (N - 2)))⁻¹).integrable_sq
    · simp only [X, dite_eq_right h, zero_pow two_ne_zero]
      exact integrable_const 0
  have hXind : ∀ N, iIndepFun ((Finset.range N).restrict (X N)) P := by
    intro N
    by_cases hn : 2 ≤ N
    · let j : {k // k ∈ Finset.range N} → Fin (N - 2 + 2) :=
        fun k => ⟨k, by have := Finset.mem_range.mp k.property; omega⟩
      have hj : Function.Injective j := by
        intro a b h
        apply Subtype.ext
        exact congrArg Fin.val h
      have h := (hind (N - 2)).comp
        (fun _ x => x / Real.sqrt (V (N - 2))) (fun _ => measurable_id.div_const _)
      have h' := h.precomp hj
      apply iIndepFun.congr _ h'
      intro k
      filter_upwards [] with ω
      simp [X, j, Finset.mem_range.mp k.property, hn, Finset.restrict]
    · let j : {k // k ∈ Finset.range N} → Fin 2 :=
        fun k => ⟨k, by have := Finset.mem_range.mp k.property; omega⟩
      have hj : Function.Injective j := by
        intro a b h
        apply Subtype.ext
        exact congrArg Fin.val h
      have h := (hind 0).comp (fun _ _ => (0 : ℝ)) (fun _ => measurable_const)
      have h' := h.precomp hj
      apply iIndepFun.congr _ h'
      intro k
      filter_upwards [] with ω
      simp [X, hn, Finset.restrict]
  have hsum (n : ℕ) (F : ℝ → ℝ) (ω : Ω) :
      (∑ k ∈ Finset.range (n + 2), F (X (n + 2) k ω)) =
        ∑ i, F (f n i ω / Real.sqrt (V n)) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [X, hk']
    rfl
  have hsumI (n : ℕ) (F : ℝ → ℝ) :
      (∑ k ∈ Finset.range (n + 2), ∫ ω, F (X (n + 2) k ω) ∂P) =
        ∑ i, ∫ ω, F (f n i ω / Real.sqrt (V n)) ∂P := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp [X, hk']
    rfl
  have hsecond (n : ℕ) : (∑ i, ∫ ω, (f n i ω) ^ 2 ∂P) = V n := by
    rw [hvar]
    apply Finset.sum_congr rfl
    intro i _
    rw [variance_eq_integral (hm n i).aemeasurable, hz]
    simp only [sub_zero]
  have hXvar : Tendsto (fun N => ∑ k ∈ Finset.range N,
      ∫ ω, (X N k ω) ^ 2 ∂P) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    apply (tendsto_add_atTop_iff_nat 2).mp
    have heq : (fun n => ∑ k ∈ Finset.range (n + 2), ∫ ω, (X (n + 2) k ω) ^ 2 ∂P) =
        fun _ => (1 : ℝ) := by
      funext n
      rw [hsumI n (fun x => x ^ 2)]
      simp_rw [div_pow, integral_div, Real.sq_sqrt (hV n).le]
      rw [← Finset.sum_div, hsecond, div_self (hV n).ne']
    rw [heq]
    simpa only [one_pow] using tendsto_const_nhds
  have hXL : LindebergConditionTriangular X P := by
    intro δ hδ
    apply (tendsto_add_atTop_iff_nat 2).mp
    have heq : (fun n => ∑ k ∈ Finset.range (n + 2),
        ∫ ω, (X (n + 2) k ω) ^ 2 *
          Set.indicator {ω' | δ < |X (n + 2) k ω'|} 1 ω ∂P) =
        fun n => (∑ i, ∫ ω, if δ * Real.sqrt (V n) < |f n i ω|
          then (f n i ω) ^ 2 else 0 ∂P) / V n := by
      funext n
      rw [Finset.sum_fin_eq_sum_range, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simp only [dite_eq_left hk']
      have heq' : (fun ω => (X (n + 2) k ω) ^ 2 *
          Set.indicator {ω' | δ < |X (n + 2) k ω'|} 1 ω) =
          fun ω => (if δ * Real.sqrt (V n) < |f n ⟨k, hk'⟩ ω|
            then (f n ⟨k, hk'⟩ ω) ^ 2 else 0) / V n := by
        funext ω
        have hs := Real.sqrt_pos.mpr (hV n)
        simp only [X, hk', Nat.le_add_left 2 n, and_self, dite_eq_left, Nat.add_sub_cancel,
          abs_div, abs_of_pos hs, lt_div_iff₀ hs, Set.indicator_apply, Set.mem_ofPred_eq,
          Pi.one_apply]
        change (f n ⟨k, hk'⟩ ω / Real.sqrt (V n)) ^ 2 *
          (if δ * Real.sqrt (V n) < |f n ⟨k, hk'⟩ ω| then 1 else 0) = _
        split_ifs <;> simp [div_pow, Real.sq_sqrt (hV n).le]
      rw [heq', integral_div]
    rw [heq]
    exact hL δ hδ
  have hclt := lindeberg_feller_clt_triangular X hXind
    (fun N k _ => hXm N k) (fun N k _ => hXz N k) (fun N k _ => hXi N k)
    1 zero_lt_one hXvar hXL
  have hnorm : ∀ n, Measurable (fun ω => (∑ i, f n i ω) / Real.sqrt (V n)) :=
    fun n => (Finset.measurable_sum _ fun i _ => hm n i).div_const _
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => (hnorm n).aemeasurable) measurable_id.aemeasurable).mpr
  intro F
  have hshift := (tendsto_add_atTop_iff_nat 2).mpr (hclt F)
  have hrows (n : ℕ) (ω : Ω) : (∑ k ∈ Finset.range (n + 2), X (n + 2) k ω) =
      (∑ i, f n i ω) / Real.sqrt (V n) := by
    simpa only [id_eq, ← Finset.sum_div] using hsum n id ω
  simp_rw [hrows] at hshift
  have hgauss : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal) = 1 := by ext; norm_num
  simp only [hgauss] at hshift
  simp_rw [integral_map (hnorm _).aemeasurable F.continuous.aestronglyMeasurable] at hshift
  convert! hshift using 1

/-- With externally fixed covariate parameters, the liability threshold score at zero is the
sum of centered genotypes times null posterior residual means. Those means, and hence the
score, have expectation zero under the prospective null law conditional on the fixed design.
The LT normalization equals sample size times squared Pearson sample correlation whenever
both sample variances are positive, and converges in distribution to a chi-square law with
one degree of freedom.

Rows have `n + 2` independent individuals, allowing heterogeneous fixed genotypes and
covariates and requiring no independence between rows. The residual `γ * g + e` has standard
normal error `e`. Conditioning on covariates and genotypes is represented by fixing them and
stipulating the null Gaussian error law under that conditional sampling measure `P`.
The asymptotic claim explicitly requires positive total score variance, the Lindeberg
condition, and consistency of the specified LT variance estimator relative to that variance.
These are additional CLT and normalization hypotheses; centering alone does not imply them.
The Lindeberg condition follows A. W. van der Vaart, Asymptotic Statistics (1998),
Proposition 2.27 (Lindeberg–Feller), and the chi-square limit applies Slutsky's lemma
(Lemma 2.8) with the consistency hypothesis.

Source: N. Zaitlen, S. Lindström, B. Pasaniuc et al., "Informed conditioning on clinical
covariates increases power in case-control association studies", PLoS Genetics 8 (2012),
e1003032, Methods "Association test using posterior mean value of underlying quantitative
trait" and Results "False-positive rate and correct null distribution",
https://doi.org/10.1371/journal.pgen.1003032. -/
public theorem liability_threshold_score_test {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    (c tbar : ι → ℝ) (m : ℝ)
    (t : (n : ℕ) → Fin (n + 2) → ι → ℝ)
    (g : (n : ℕ) → Fin (n + 2) → ℝ)
    (e : (n : ℕ) → Fin (n + 2) → Ω → ℝ)
    (hcenter : ∀ n, ∑ i, g n i = 0)
    (hem : ∀ n i, Measurable (e n i))
    (he : ∀ n i, HasLaw (e n i) (gaussianReal 0 1) P)
    (hindep : ∀ n, iIndepFun (e n) P) :
    letI : IsProbabilityMeasure (chiSquareMeasure 1) :=
      isProbabilityMeasure_chiSquareMeasure one_pos
    let μ := fun n i => ∑ j, c j * (t n i j - tbar j) + m
    let z := fun n i => caseInd (fun ω => μ n i + e n i ω) 0
    let r := fun n ω i => posteriorResidual (μ n i) (z n i ω)
    let U := fun n ω => ∑ i, g n i * r n ω i
    let V := fun n => ∑ i, variance (fun ω => g n i * r n ω i) P
    let Vhat := fun n ω => ltVarianceEstimator (g n) (r n ω)
    (∀ n i γ, P.real {ω | caseInd (fun x => μ n i + (γ * g n i + e n i x)) 0 ω = 1} =
      cdf (gaussianReal 0 1) (μ n i + γ * g n i)) ∧
    (∀ n ω, HasDerivAt (logLikelihood (μ n) (g n) (fun i => z n i ω)) (U n ω) 0) ∧
    (∀ n i ω, r n ω i = ∫ x, e n i x ∂P[|{x | z n i x = z n i ω}]) ∧
    (∀ n i, ∫ ω, r n ω i ∂P = 0) ∧
    (∀ n, ∫ ω, U n ω ∂P = 0) ∧
    (∀ n ω, 0 < sxy (g n) (g n) → 0 < sxy (r n ω) (r n ω) →
      U n ω ^ 2 / Vhat n ω = (n + 2 : ℕ) * sampleCorrelation (g n) (r n ω) ^ 2) ∧
    (∀ (_hV : ∀ n, 0 < V n)
      (_hLindeberg : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
        (∑ i, ∫ ω, if δ * Real.sqrt (V n) < |g n i * r n ω i|
          then (g n i * r n ω i) ^ 2 else 0 ∂P) / V n) atTop (𝓝 0))
      (_hconsistent : TendstoInMeasure P (fun n ω => Vhat n ω / V n) atTop (fun _ => 1)),
      TendstoInDistribution (fun n ω => U n ω ^ 2 / Vhat n ω) atTop
        (id : ℝ → ℝ) (fun _ => P) (chiSquareMeasure 1))
    := by
  classical
  intro μ z r U V Vhat
  let : IsProbabilityMeasure (chiSquareMeasure 1) :=
    isProbabilityMeasure_chiSquareMeasure one_pos
  have hrm : ∀ n i, Measurable (fun ω => r n ω i) :=
    fun n i => residual_measurable (μ n i) (e n i) (hem n i)
  have hri : ∀ n i, MemLp (fun ω => r n ω i) 2 P :=
    fun n i => residual_memLp P (μ n i) (e n i) (hem n i)
  have hrz : ∀ n i, ∫ ω, r n ω i ∂P = 0 :=
    fun n i => residual_mean P (μ n i) (e n i) (hem n i) (he n i)
  have hVm : ∀ n, Measurable (Vhat n) := by
    intro n
    simp only [Vhat, ltVarianceEstimator, sxy,
      MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div]
    fun_prop
  refine ⟨?_, ?_, ?_, hrz, ?_, ?_, ?_⟩
  · intro n i γ
    have hc := (posterior_mean_residual_liability (hem n i) (he n i)
      c tbar (t n i) (m + γ * g n i)).1
    simpa only [μ, add_assoc] using hc
  · intro n ω
    exact likelihood_derivative (μ n) (g n) (fun i => z n i ω)
  · intro n i ω
    obtain ⟨_, _, _, hc, ht, _⟩ :=
      posterior_mean_residual_liability (hem n i) (he n i) c tbar (t n i) m
    by_cases hz : z n i ω = 1
    · change posteriorResidual (μ n i) (z n i ω) = _
      rw [hz]
      simpa only [μ, posteriorResidual, one_mul, sub_self, zero_mul, zero_div, sub_zero]
        using hc.symm
    · have hz0 : z n i ω = 0 := by
        simp only [z, caseInd, Set.indicator_apply] at hz ⊢
        split_ifs at hz ⊢ <;> simp_all
      change posteriorResidual (μ n i) (z n i ω) = _
      rw [hz0]
      simpa only [μ, posteriorResidual, zero_mul, sub_zero, one_mul, zero_div, zero_sub]
        using ht.symm
  · intro n
    rw [integral_finsetSum _ (fun i _ => ((hri n i).integrable (by norm_num)).const_mul (g n i))]
    simp only [integral_const_mul, hrz, mul_zero, Finset.sum_const_zero]
  · intro n ω hg hr
    simpa only [Fintype.card_fin] using statistic_identity (g n) (r n ω) (hcenter n) hg hr
  · intro hV hL hconsistent
    let f := fun n i ω => g n i * r n ω i
    have hfm : ∀ n i, Measurable (f n i) := fun n i => (hrm n i).const_mul _
    have hfi : ∀ n i, MemLp (f n i) 2 P := fun n i => (hri n i).const_mul _
    have hfz : ∀ n i, ∫ ω, f n i ω ∂P = 0 := by
      intro n i
      simp only [f, integral_const_mul, hrz, mul_zero]
    have hfind : ∀ n, iIndepFun (f n) P := by
      intro n
      exact (hindep n).comp (fun i x => g n i *
        posteriorResidual (μ n i) (caseInd (fun y => μ n i + y) 0 x))
        (fun i => (residual_measurable (μ n i) id measurable_id).const_mul (g n i))
    have hnormal := normalized_array_clt P f hfm hfi hfz hfind V (fun _ => rfl) hV hL
    have hsquared := hnormal.continuous_comp (g := fun x : ℝ => x ^ 2) (by fun_prop)
    have hratio := hsquared.div_of_tendstoInMeasure_const one_ne_zero hconsistent
      (fun n => ((hVm n).div_const (V n)).aemeasurable)
    have hstat : (fun n ω => ((∑ i, f n i ω) / Real.sqrt (V n)) ^ 2 / (Vhat n ω / V n)) =
        fun n ω => U n ω ^ 2 / Vhat n ω := by
      funext n ω
      rw [div_pow, Real.sq_sqrt (hV n).le]
      change (U n ω ^ 2 / V n) / (Vhat n ω / V n) = _
      rw [div_div_div_cancel_right₀ (hV n).ne']
    have hlimit : (fun x : ℝ => (id x) ^ 2 / 1) = fun x => x ^ 2 := by
      funext x
      simp only [id_eq, div_one]
    simp only [Function.comp_apply] at hratio
    rw [hstat, hlimit] at hratio
    exact hratio.congr_hasLaw ⟨(by fun_prop), gaussianReal_map_sq⟩ HasLaw.id

end WantedExt.Biology.LiabilityThresholdScoreWanted
