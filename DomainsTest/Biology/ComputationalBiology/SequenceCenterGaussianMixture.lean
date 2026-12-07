/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture

@[expose] public section

/-!
# Tests for the distance-based Gaussian mixture with sequence centers

The examples unfold every definition of the model. The test dissimilarity `D x y = 2 x - y` is
not symmetric, so swapping the sequence and the center changes the kernel; the test parameter has
two clusters with different weights `1/4, 3/4`, variances `1, 4` and centers `x 2 = 3`,
`x 0 = 0`, so swapping indices changes every value. The center-prior and joint-prior examples use
three sequences, except the zero center prior for too many clusters, which uses one; the evidence
and posterior examples use one observed sequence, where only one cluster can have its own center.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Real Set
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (marginal)
open Domains.Biology.ComputationalBiology.SequenceCenterGaussianMixture
open scoped ENNReal NNReal

namespace DomainsTest.Biology.ComputationalBiology.SequenceCenterGaussianMixture

/-- **Asymmetric test dissimilarity.** `Dt x y = 2 x - y` on real numbers, so `Dt 1 0 = 2` and
`Dt 0 1 = -1`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
def Dt : ℝ → ℝ → ℝ := fun x y => 2 * x - y

/-- **Test sequences.** Three observed sequences, coded as the real numbers `0`, `1` and `3`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
def xt : Fin 3 → ℝ := ![0, 1, 3]

/-- **Test parameter.** Two clusters with weights `1/4` and `3/4`, variances `1` and `4`, and
center indices `2` and `0`, so the centers are the sequences `3` and `0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
noncomputable def θt : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → Fin 3) :=
  (![1 / 4, 3 / 4], ![1, 4], ![2, 0])

/-! ## The kernel -/

/-- At distance `Dt 1 2 = 0` and variance `4` the kernel is `(2 π · 4)^(-1/2)`. -/
example : kernel Dt 4 1 2 = (√(2 * π * 4))⁻¹ := by
  rw [kernel, gaussianPDFReal, Real.coe_toNNReal _ (by norm_num)]
  norm_num [Dt]

/-- At distance `Dt 3 4 = 2` and variance `2` the kernel is `(2 π · 2)^(-1/2) e^(-1)`. -/
example : kernel Dt 2 3 4 = (√(2 * π * 2))⁻¹ * exp (-1) := by
  rw [kernel, gaussianPDFReal, Real.coe_toNNReal _ (by norm_num)]
  congr 2
  norm_num [Dt]

/-- The kernel at distance `2` is not the value `(2 π · 2)^(-1/2)` at distance `0`. -/
example : kernel Dt 2 3 4 ≠ (√(2 * π * 2))⁻¹ := by
  rw [kernel_eq Dt two_pos]
  intro h
  have hc : (√(2 * π * 2))⁻¹ ≠ 0 := by positivity
  have h1 : exp (-(Dt 3 4) ^ 2 / (2 * 2)) = 1 :=
    mul_left_cancel₀ hc (h.trans (mul_one _).symm)
  rw [exp_eq_one_iff] at h1
  norm_num [Dt] at h1

/-- The order of sequence and center matters: `Dt 4 3 = 5` while `Dt 3 4 = 2`. -/
example : kernel Dt 2 4 3 ≠ kernel Dt 2 3 4 := by
  rw [kernel_eq Dt two_pos, kernel_eq Dt two_pos]
  simp only [Dt]
  norm_num
  positivity

/-- A nonpositive variance gives the kernel `0`. -/
example : kernel Dt (-1) 0 1 = 0 := by
  rw [kernel, Real.toNNReal_of_nonpos (by norm_num)]
  simp

/-! ## The cut-off kernel -/

/-- At distance `Dt 7 0 = 14 < 15` the cut-off kernel is the kernel. -/
example : truncKernel Dt 1 7 0 = kernel Dt 1 7 0 := by
  have h : Dt 7 0 < 15 := by norm_num [Dt]
  simp only [truncKernel, h, ↓reduceIte]

/-- At distance exactly `Dt (15/2) 0 = 15` the cut-off kernel is `0`. -/
example : truncKernel Dt 1 (15 / 2) 0 = 0 := by
  have h : ¬ Dt (15 / 2) 0 < 15 := by norm_num [Dt]
  simp only [truncKernel, h, ↓reduceIte]

/-- At distance `Dt 8 0 = 16` the cut-off kernel is `0`. -/
example : truncKernel Dt 1 8 0 = 0 := by
  have h : ¬ Dt 8 0 < 15 := by norm_num [Dt]
  simp only [truncKernel, h, ↓reduceIte]

/-- Below the cut-off the cut-off kernel is not `0`. -/
example : truncKernel Dt 1 7 0 ≠ 0 := by
  have h : Dt 7 0 < 15 := by norm_num [Dt]
  simp only [truncKernel, h, ↓reduceIte]
  exact (kernel_pos Dt one_pos 7 0).ne'

/-! ## The mixture with latent labels -/

/-- Sequence `1` with label `0`: weight `1/4`, variance `1`, center `xt 2 = 3`. -/
example : joint Dt xt θt 1 0 = 1 / 4 * kernel Dt 1 1 3 := by
  simp [joint, θt, xt]

/-- Sequence `1` with label `1`: weight `3/4`, variance `4`, center `xt 0 = 0`. -/
example : joint Dt xt θt 1 1 = 3 / 4 * kernel Dt 4 1 0 := by
  simp [joint, θt, xt]

/-- The mixture density of sequence `1` is `1/4 * f(1; 3, 1) + 3/4 * f(1; 0, 4)`. -/
example : marginal (joint Dt xt) θt 1 = 1 / 4 * kernel Dt 1 1 3 + 3 / 4 * kernel Dt 4 1 0 := by
  simp [marginal, joint, θt, xt, Fin.sum_univ_two]

/-- The likelihood multiplies the mixture densities of the three sequences. -/
example : likelihood Dt xt θt =
    (1 / 4 * kernel Dt 1 0 3 + 3 / 4 * kernel Dt 4 0 0) *
      (1 / 4 * kernel Dt 1 1 3 + 3 / 4 * kernel Dt 4 1 0) *
        (1 / 4 * kernel Dt 1 3 3 + 3 / 4 * kernel Dt 4 3 0) := by
  simp [likelihood, marginal, joint, θt, xt, Fin.sum_univ_two, Fin.prod_univ_three]

/-- With one sequence `1` and one cluster centered at it with variance `2`, the likelihood is
`f(1; 1, 2) = (2 π · 2)^(-1/2) e^(-1/4)` (here `Dt 1 1 = 1`). -/
example : likelihood Dt ![1] ((![1], ![2], ![0]) : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1)) =
    (√(2 * π * 2))⁻¹ * exp (-1 / 4) := by
  simp only [likelihood, marginal, joint, Fin.sum_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_mul]
  rw [kernel_eq Dt two_pos]
  congr 2
  norm_num [Dt]

/-- The label vector `(0, 1, 1)` has probability `1/4 * 3/4 * 3/4 = 9/64`. -/
example : labelProb θt ![0, 1, 1] = 9 / 64 := by
  simp [labelProb, θt, Fin.prod_univ_three]
  norm_num

/-- The label vector `(1, 0, 0)` has probability `3/4 * 1/4 * 1/4 = 3/64`. -/
example : labelProb θt ![1, 0, 0] = 3 / 64 := by
  simp [labelProb, θt, Fin.prod_univ_three]
  norm_num

/-- Given the labels `(0, 1, 1)`, each sequence is scored by the kernel of its own cluster. -/
example : condLikelihood Dt xt θt ![0, 1, 1] =
    kernel Dt 1 0 3 * kernel Dt 4 1 0 * kernel Dt 4 3 0 := by
  simp [condLikelihood, θt, xt, Fin.prod_univ_three]

/-- The labels of the test parameter have total probability `1`. -/
example : ∑ z : Fin 3 → Fin 2, labelProb θt z = 1 :=
  sum_labelProb θt (by simp [θt, Fin.sum_univ_two]; norm_num)

/-! ## Priors -/

/-- The symmetric Dirichlet prior on three weights has mean `1/3` for each weight. -/
example : ∫⁻ w, ENNReal.ofReal (w 0) ∂weightPrior 2 5 = ENNReal.ofReal (1 / 3) := by
  rw [weightPrior, lintegral_dirichletMeasure_apply (fun _ => by norm_num)]
  congr 1
  norm_num [Fin.sum_univ_three]

/-- **Truncated test prior has total mass one on its interval.** For shape `1`, rate `2` and
`[L, U] = [1, 2]`, the truncated inverse-gamma law gives `[1, 2]` mass `1`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.4
("Prior setting"), doi:10.1093/bioinformatics/btq725. -/
theorem truncInvGamma_test_Icc : truncInvGammaMeasure 1 2 1 2 (Icc 1 2) = 1 := by
  have := isProbabilityMeasure_invGammaMeasure one_pos two_pos
  rw [truncInvGammaMeasure, cond_apply measurableSet_Icc, inter_self,
    ENNReal.inv_mul_cancel (invGammaMeasure_Icc_pos one_pos two_pos one_pos one_lt_two).ne'
      (measure_ne_top _ _)]

/-- Both variances in `[1, 2]`: the variance prior gives mass `1`. -/
example : varPrior 2 1 2 1 2 (univ.pi fun _ => Icc 1 2) = 1 := by
  have := isProbabilityMeasure_truncInvGammaMeasure one_pos two_pos one_pos one_lt_two
  rw [varPrior, Measure.pi_pi]
  simp [truncInvGamma_test_Icc]

/-- The second variance in `(3, ∞)`: the variance prior gives mass `0`. -/
example : varPrior 2 1 2 1 2 (univ.pi ![Icc 1 2, Ioi 3]) = 0 := by
  have := isProbabilityMeasure_truncInvGammaMeasure one_pos two_pos one_pos one_lt_two
  rw [varPrior, Measure.pi_pi, Fin.prod_univ_two]
  have h : truncInvGammaMeasure 1 2 1 2 (Ioi 3) = 0 := by
    rw [truncInvGammaMeasure, cond_apply measurableSet_Icc]
    have h' : Icc (1 : ℝ) 2 ∩ Ioi 3 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h2⟩, h3⟩
      linarith
    rw [h', measure_empty, mul_zero]
  simp [h]

/-- The injective center map `(2, 0)` has prior mass `1 / (3 · 2) = 1/6`. -/
example : centerPrior 3 2 {![2, 0]} = 6⁻¹ := by
  rw [centerPrior, smul_apply, Measure.restrict_apply (measurableSet_singleton _)]
  have hinj : Function.Injective (![2, 0] : Fin 2 → Fin 3) := by decide
  rw [Set.singleton_inter_of_mem (show (![2, 0] : Fin 2 → Fin 3) ∈ {c | Function.Injective c}
    from hinj), Measure.count_singleton, smul_eq_mul, mul_one]
  norm_num [Nat.descFactorial]

/-- The non-injective center map `(1, 1)` has prior mass `0`. -/
example : centerPrior 3 2 {![1, 1]} = 0 := by
  rw [centerPrior, smul_apply, Measure.restrict_apply (measurableSet_singleton _)]
  have hinj : ¬ Function.Injective (![1, 1] : Fin 2 → Fin 3) := by decide
  rw [Set.singleton_inter_of_notMem (show (![1, 1] : Fin 2 → Fin 3) ∉ {c | Function.Injective c}
    from hinj), measure_empty, smul_zero]

/-- **No centers without replacement for too many clusters.** With one observed sequence and
`n + 2` clusters the center prior is the zero measure.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem centerPrior_one_eq_zero (n : ℕ) : centerPrior 1 (n + 2) = 0 := by
  have h : {c : Fin (n + 2) → Fin 1 | Function.Injective c} = ∅ := by
    ext c
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hc
    have := Fintype.card_le_of_injective c hc
    simp at this
  rw [centerPrior, h, Measure.restrict_empty, smul_zero]

/-- The joint prior of three sequences with two clusters gives the center map `(2, 0)` mass
`1/6` whatever the weights and variances. -/
example : prior 3 1 1 1 2 1 2 (univ ×ˢ (univ ×ˢ {![2, 0]})) = 6⁻¹ := by
  have hP : IsProbabilityMeasure (truncInvGammaMeasure 1 2 1 2) :=
    isProbabilityMeasure_truncInvGammaMeasure one_pos two_pos one_pos one_lt_two
  have hW : IsProbabilityMeasure (weightPrior 1 1) :=
    isProbabilityMeasure_dirichletMeasure fun _ => one_pos
  have hV : IsProbabilityMeasure (varPrior 2 1 2 1 2) := by
    unfold varPrior
    infer_instance
  have hC : IsProbabilityMeasure (centerPrior 3 2) := isProbabilityMeasure_centerPrior (by norm_num)
  have hinj : Function.Injective (![2, 0] : Fin 2 → Fin 3) := by decide
  rw [prior, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul,
    centerPrior_singleton]
  simp only [hinj, ↓reduceIte]
  norm_num [Nat.descFactorial]

/-! ## Evidence and posteriors -/

/-- **Difference dissimilarity.** `Ds x y = x - y`, so `Ds y y = 0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
def Ds : ℝ → ℝ → ℝ := fun x y => x - y

/-- **One observed sequence.** The single sequence is coded as the real number `5`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
def x1 : Fin 1 → ℝ := ![5]

/-- **Evidence for too many clusters vanishes.** With one observed sequence the evidence for
`n + 2` clusters is `0`.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem evidence_x1_succ (n : ℕ) : evidence Ds x1 (n + 1) 1 1 2 1 4 = 0 := by
  rw [evidence, prior, centerPrior_one_eq_zero, Measure.prod_zero, Measure.prod_zero,
    lintegral_zero_measure]

/-- With one sequence and one cluster the likelihood is `w₀ (2 π s)^(-1/2)` with `w₀ = 1` and
`s ∈ [1, 4]` almost surely, so the evidence lies between `(8 π)^(-1/2)` and `(2 π)^(-1/2)`. -/
example : ENNReal.ofReal (√(8 * π))⁻¹ ≤ evidence Ds x1 0 1 1 2 1 4 ∧
    evidence Ds x1 0 1 1 2 1 4 ≤ ENNReal.ofReal (√(2 * π))⁻¹ := by
  have hpr := isProbabilityMeasure_prior (N := 1) (n := 0) le_rfl one_pos one_pos two_pos one_pos
    (by norm_num : (1 : ℝ) < 4)
  have hlik : ∀ θ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1), θ.1 0 = 1 → 0 < θ.2.1 0 →
      likelihood Ds x1 θ = (√(2 * π * θ.2.1 0))⁻¹ := by
    intro θ h1 hs
    have hc : θ.2.2 0 = 0 := Subsingleton.elim _ _
    simp only [likelihood, marginal, joint, Fin.sum_univ_one, Fin.prod_univ_one, h1, one_mul, hc]
    rw [kernel_eq Ds hs]
    simp [Ds]
  have hae := ae_prior 1 0 1 one_pos two_pos one_pos (by norm_num : (1 : ℝ) < 4)
  constructor
  · calc ENNReal.ofReal (√(8 * π))⁻¹ = ∫⁻ _θ, ENNReal.ofReal (√(8 * π))⁻¹ ∂prior 1 0 1 1 2 1 4 := by
          simp
      _ ≤ evidence Ds x1 0 1 1 2 1 4 := by
          refine lintegral_mono_ae (hae.mono fun θ hθ => ENNReal.ofReal_le_ofReal ?_)
          have h1 : θ.1 0 = 1 := by simpa using hθ.1.2
          have hs := hθ.2.1 0
          have hs0 : 0 < θ.2.1 0 := one_pos.trans_le hs.1
          rw [hlik θ h1 hs0]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos pi_pos) hs0))
            (Real.sqrt_le_sqrt (by nlinarith [hs.2, pi_pos]))
  · calc evidence Ds x1 0 1 1 2 1 4 ≤ ∫⁻ _θ, ENNReal.ofReal (√(2 * π))⁻¹ ∂prior 1 0 1 1 2 1 4 := by
          refine lintegral_mono_ae (hae.mono fun θ hθ => ENNReal.ofReal_le_ofReal ?_)
          have h1 : θ.1 0 = 1 := by simpa using hθ.1.2
          have hs := hθ.2.1 0
          have hs0 : 0 < θ.2.1 0 := one_pos.trans_le hs.1
          rw [hlik θ h1 hs0]
          exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos two_pos pi_pos))
            (Real.sqrt_le_sqrt (by nlinarith [hs.1, pi_pos]))
      _ = ENNReal.ofReal (√(2 * π))⁻¹ := by simp

/-- With one sequence the evidence for two clusters is `0`: no injective center map exists. -/
example : evidence Ds x1 1 1 1 2 1 4 = 0 := evidence_x1_succ 0

/-- **The test evidence for one cluster is positive and finite.**

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.1
("Gaussian mixture model"), doi:10.1093/bioinformatics/btq725. -/
theorem evidence_x1_zero : evidence Ds x1 0 1 1 2 1 4 ≠ 0 ∧ evidence Ds x1 0 1 1 2 1 4 ≠ ∞ :=
  ⟨(evidence_pos Ds x1 le_rfl one_pos one_pos two_pos one_pos (by norm_num)).ne',
    ((evidence_le Ds x1 0 one_pos one_pos two_pos one_pos (by norm_num)).trans_lt
      ENNReal.ofReal_lt_top).ne⟩

/-- The posterior given one cluster has total mass `1`. -/
example : paramPosterior Ds x1 0 1 1 2 1 4 univ = 1 := by
  rw [paramPosterior, smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel evidence_x1_zero.1 evidence_x1_zero.2

/-- The posterior given one cluster gives no mass to variances greater than `U = 4`. -/
example : paramPosterior Ds x1 0 1 1 2 1 4 {θ | 4 < θ.2.1 0} = 0 := by
  have hs : MeasurableSet {θ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1) | 4 < θ.2.1 0} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp (measurable_fst.comp
      measurable_snd))
  rw [paramPosterior, smul_apply, withDensity_apply _ hs]
  have h0 : prior 1 0 1 1 2 1 4 {θ | 4 < θ.2.1 0} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_prior 1 0 1 one_pos two_pos one_pos (by norm_num : (1 : ℝ) < 4)] with θ hθ
    simp only [not_lt]
    exact (hθ.2.1 0).2
  rw [setLIntegral_measure_zero _ _ h0, smul_zero]

/-- With one sequence, two clusters get posterior weight `0`. -/
example : clusterWeight 1 Ds x1 1 1 2 1 4 1 = 0 := by
  rw [clusterWeight, evidence_x1_succ, mul_zero]

/-- The Poisson factor of one cluster is the Poisson mass of `{1}`, `2 e^(-2)` for rate `2`,
not the mass `e^(-2)` of `{0}`. -/
example : clusterWeight 2 Ds x1 1 1 2 1 4 0 =
    ENNReal.ofReal (2 * exp (-2)) * evidence Ds x1 0 1 1 2 1 4 := by
  rw [clusterWeight, poissonMeasure_singleton]
  congr 2
  norm_num [mul_comm]

/-- With one sequence, one cluster gets positive posterior weight. -/
example : clusterWeight 1 Ds x1 1 1 2 1 4 0 ≠ 0 := by
  rw [clusterWeight, poissonMeasure_singleton]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' evidence_x1_zero.1

/-- **The total cluster weight with one sequence.** Only `k = 1` contributes.

Source: X. Hao, R. Jiang and T. Chen, Bioinformatics 27(5) (2011), 611–618, Section 2.2
("The birth–death process"), doi:10.1093/bioinformatics/btq725. -/
theorem tsum_clusterWeight_x1 :
    ∑' n, clusterWeight 1 Ds x1 1 1 2 1 4 n = clusterWeight 1 Ds x1 1 1 2 1 4 0 := by
  refine tsum_eq_single 0 fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [clusterWeight, evidence_x1_succ, mul_zero]

/-- With one sequence the posterior on the number of clusters puts mass `1` on `k = 1`. -/
example : clusterPosterior 1 Ds x1 1 1 2 1 4 {1} = 1 := by
  have hw : clusterWeight 1 Ds x1 1 1 2 1 4 0 ≠ 0 := by
    rw [clusterWeight, poissonMeasure_singleton]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' evidence_x1_zero.1
  have hw' : clusterWeight 1 Ds x1 1 1 2 1 4 0 ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) evidence_x1_zero.2
  rw [clusterPosterior, smul_apply, Measure.sum_apply _ (measurableSet_singleton 1),
    tsum_clusterWeight_x1, smul_eq_mul]
  have hsum : ∑' n, (clusterWeight 1 Ds x1 1 1 2 1 4 n • Measure.dirac (n + 1)) {1} =
      clusterWeight 1 Ds x1 1 1 2 1 4 0 := by
    rw [tsum_eq_single 0 fun n hn => ?_]
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [clusterWeight, evidence_x1_succ, mul_zero, zero_smul]
      rfl
  rw [hsum, ENNReal.inv_mul_cancel hw hw']

/-- The posterior on the number of clusters gives `k = 0` no mass. -/
example : clusterPosterior 1 Ds x1 1 1 2 1 4 {0} = 0 := by
  rw [clusterPosterior, smul_apply, Measure.sum_apply _ (measurableSet_singleton 0)]
  simp

/-! ## Hyperparameter and likelihood checks -/

/-- With two weights and concentration `2`, the product of the weights has prior mean `1/5`, that
is `γ / (2 (2 γ + 1))`; the concentration `1` would give `1/6`. -/
example : ∫⁻ w, ENNReal.ofReal (w 0) * ENNReal.ofReal (w 1) ∂weightPrior 1 2 =
    ENNReal.ofReal (1 / 5) := by
  have h := congrArg (fun μ : Measure (Fin 2 → ℝ) => μ univ)
    (withDensity_prod_pow_dirichletMeasure (α := fun _ : Fin 2 => (2 : ℝ)) (fun _ => two_pos)
      (fun _ => 1))
  have hP : IsProbabilityMeasure
      (dirichletMeasure fun i : Fin 2 => (2 : ℝ) + ((fun _ : Fin 2 => (1 : ℕ)) i : ℝ)) :=
    isProbabilityMeasure_dirichletMeasure fun _ => by positivity
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one, pow_one] at h
  have hw : ∀ w : Fin 2 → ℝ,
      ∏ i, ENNReal.ofReal (w i) = ENNReal.ofReal (w 0) * ENNReal.ofReal (w 1) := fun w =>
    Fin.prod_univ_two _
  simp only [hw] at h
  rw [weightPrior, h]
  congr 1
  have g2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num
  have g3 : Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have g4 : Gamma 4 = 6 := by
    rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have g6 : Gamma 6 = 120 := by
    rw [show (6 : ℝ) = (5 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  simp only [multiBeta, Nat.cast_one]
  norm_num [g2, g3, g4, g6]

/-- The variance prior of one cluster with shape `3` and rate `2` is the truncated inverse-gamma
law with shape `3` and rate `2`, in this order. -/
example (s : Set ℝ) :
    varPrior 1 3 2 1 2 (univ.pi fun _ => s) = truncInvGammaMeasure 3 2 1 2 s := by
  have := isProbabilityMeasure_truncInvGammaMeasure (a := 3) (r := 2) (by norm_num) two_pos
    one_pos one_lt_two
  rw [varPrior, Measure.pi_pi, Fin.prod_univ_one]

/-- The joint prior passes the concentration `5` to the weight prior and the shape `3` and rate `2`
to the variance prior. -/
example (s t : Set (Fin 2 → ℝ)) (u : Set (Fin 2 → Fin 3)) :
    prior 3 1 5 3 2 1 2 (s ×ˢ (t ×ˢ u)) =
      weightPrior 1 5 s * (varPrior 2 3 2 1 2 t * centerPrior 3 2 u) := by
  have hP : IsProbabilityMeasure (truncInvGammaMeasure 3 2 1 2) :=
    isProbabilityMeasure_truncInvGammaMeasure (by norm_num) two_pos one_pos one_lt_two
  have hW : IsProbabilityMeasure (weightPrior 1 5) :=
    isProbabilityMeasure_dirichletMeasure fun _ => by norm_num
  have hV : IsProbabilityMeasure (varPrior 2 3 2 1 2) := by
    unfold varPrior
    infer_instance
  have hC : IsProbabilityMeasure (centerPrior 3 2) :=
    isProbabilityMeasure_centerPrior (by norm_num)
  rw [prior, Measure.prod_prod, Measure.prod_prod]

/-- The posterior given one cluster weights the prior by the likelihood: the variances at most `2`
get `(evidence)⁻¹ ∫ f(5; 5, σ²)` over that set, not their prior mass. -/
example : paramPosterior Ds x1 0 1 1 2 1 4 {θ | θ.2.1 0 ≤ 2} =
    (evidence Ds x1 0 1 1 2 1 4)⁻¹ *
      ∫⁻ θ in {θ | θ.2.1 0 ≤ 2}, ENNReal.ofReal (likelihood Ds x1 θ) ∂prior 1 0 1 1 2 1 4 := by
  have hs : MeasurableSet {θ : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → Fin 1) | θ.2.1 0 ≤ 2} :=
    measurableSet_le ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd))
      measurable_const
  rw [paramPosterior, smul_apply, withDensity_apply _ hs, smul_eq_mul]

end DomainsTest.Biology.ComputationalBiology.SequenceCenterGaussianMixture
