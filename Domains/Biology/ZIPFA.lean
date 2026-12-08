/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ZIPFA
public import MathlibExt.Probability.PoissonWeakConvergence
public import MathlibExt.Probability.MedianOfMeans
public import CSLibExt.MachineLearning.LatentVariable.ExpectationMaximization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# ZIPFA normalization and alternating EM fitting

Proof of `WantedExt.Biology.Omics.ZIPFAWanted.zipfa_model_and_fitting`: for parameters
with `K` factors over an array with positive row totals and library sizes set to the row
totals divided by their median, the median is positive, the number of factors `K` is below
both `n` and `m` and the shape is positive, the per-cell log-rate/log-mean/log-odds
identities and the exponential, mixture and zero-mass forms hold, the zero-probability
curve is strictly decreasing, the count law is the product of the cell laws with the stated
mass (equal to the masked likelihood), and block EM maximizers give generalized EM steps
along which the masked likelihood is monotone, bounded in `(0, 1]` and convergent.

Source: T. Xu, R. T. Demmer and G. Li, "Zero-inflated Poisson factor model with application to
microbiome read counts", Biometrics, <https://doi.org/10.1111/biom.13272> (PMC7594114): Section 2.1
and equation (1) for the model and likelihood, and Section 2.2 for the alternating maximization
of the likelihood. The generalized-EM, masked-likelihood form is derived here.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.Omics.ZIPFAWanted

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology
open Domains.Biology.Omics.ZIPFA
open MathlibExt.Probability.PoissonWeakConvergence (poissonProbMeasure)
open MathlibExt.Probability.MedianOfMeans (sampleMedian)
open MathlibExt.Probability.Statistics.PoissonLikelihood (poissonLik)

/-- Median row total, averaging the lower and upper middle values for even sample sizes. -/
noncomputable def libraryMedian {n m : ℕ} (A : Fin n × Fin m → ℕ) : ℝ :=
  (sampleMedian (fun i => ((∑ j, A (i, j) : ℕ) : ℝ)) -
    sampleMedian (fun i => -((∑ j, A (i, j) : ℕ) : ℝ))) / 2

/-- Likelihood restricted to an observed set of cells; omitted cells contribute no factor. -/
noncomputable def maskedLikelihood {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (P : Parameters n m K) : ℝ :=
  ∏ c ∈ S, (P.cellLaw c.1 c.2).real {A c}

/-- Joint cell mass with a Boolean structural-zero indicator (`true` means structural). -/
noncomputable def latentMass {n m K : ℕ} (P : Parameters n m K)
    (x : (Fin n × Fin m) × ℕ) (z : Bool) : ℝ :=
  if z then (if x.2 = 0 then (P.zeroProb x.1.1 x.1.2 : ℝ) else 0)
  else (1 - (P.zeroProb x.1.1 x.1.2 : ℝ)) * poissonLik (P.mean x.1.1 x.1.2) x.2

/-- The observed cells and counts, enumerated for the finite-data EM objective `emQ`. -/
noncomputable def emData {n m : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) :
    Fin (Fintype.card S) → (Fin n × Fin m) × ℕ :=
  fun t => let c := ((Fintype.equivFin S).symm t).val; (c, A c)

/-- A generalized EM M-step with library sizes and the other factor block fixed.
The E-step is the posterior used by `emQ`, including zero posterior structural mass at a
positive observation. An attained maximum of the block objective is a sufficient case. -/
noncomputable def emStep {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K) : Prop :=
  Q.offset = P.offset ∧
    (if fixScores then Q.scores = P.scores else Q.loadings = P.loadings) ∧
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData A S) P P ≤
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData A S) Q P

/-- A regression block fitted by a run of some positive, finite number of generalized EM steps
(the number of steps is part of the witness). -/
noncomputable def regressionEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K) : Prop :=
  ∃ (T : ℕ) (path : ℕ → Parameters n m K), 0 < T ∧ path 0 = P ∧ path T = Q ∧
    ∀ t < T, emStep A S fixScores (path t) (path (t + 1))

/-- Alternate loading/shape and score/shape regression fits, beginning with scores fixed. -/
noncomputable def alternatingEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (path : ℕ → Parameters n m K) : Prop :=
  ∀ t, regressionEM A S (decide (t % 2 = 0)) (path t) (path (t + 1))

/-- Library sizes are positive reals. -/
private theorem offset_pos_real {n m K : ℕ} (P : Parameters n m K) (i : Fin n) :
    0 < (P.offset i : ℝ) := by
  exact_mod_cast P.offset_pos i

/-- Poisson-component means are positive. -/
private theorem mean_pos {n m K : ℕ} (P : Parameters n m K) (i : Fin n) (j : Fin m) :
    0 < (P.mean i j : ℝ) := by
  have ho := offset_pos_real P i
  have he := exp_pos (P.logRate i j)
  change 0 < (P.offset i : ℝ) * exp (P.logRate i j)
  exact mul_pos ho he

/-- Structural-zero probabilities are positive. -/
private theorem zeroProb_pos {n m K : ℕ} (P : Parameters n m K) (i : Fin n) (j : Fin m) :
    0 < (P.zeroProb i j : ℝ) :=
  Real.sigmoid_pos _

/-- Structural-zero probabilities are below one. -/
private theorem zeroProb_lt_one {n m K : ℕ} (P : Parameters n m K) (i : Fin n) (j : Fin m) :
    (P.zeroProb i j : ℝ) < 1 :=
  Real.sigmoid_lt_one _

/-- Every cell mass is positive. -/
private theorem cellMass_pos {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m) (k : ℕ) :
    0 < (P.cellLaw c.1 c.2).real {k} := by
  have hp := zeroProb_pos P c.1 c.2
  have h1p : (0 : ℝ) < 1 - (P.zeroProb c.1 c.2 : ℝ) := by
    have h := zeroProb_lt_one P c.1 c.2
    linarith
  have hlik :=
    MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_pos
      (mean_pos P c.1 c.2) k
  have hcell : P.cellLaw c.1 c.2 = zipMeasure (P.zeroProb c.1 c.2) (P.mean c.1 c.2) := rfl
  rw [hcell, zipMeasure_real_singleton]
  split_ifs with hk
  · have hnn : (0 : ℝ) ≤ (1 - (P.zeroProb c.1 c.2 : ℝ)) * poissonLik (P.mean c.1 c.2) k :=
      mul_nonneg h1p.le hlik.le
    linarith
  · rw [zero_add]
    exact mul_pos h1p hlik

/-- Every cell mass is at most one. -/
private theorem cellMass_le_one {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) :
    (P.cellLaw c.1 c.2).real {k} ≤ 1 :=
  measureReal_le_one

/-- The Poisson likelihood in expanded form. -/
private theorem poissonLik_eq {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m) (k : ℕ) :
    poissonLik (P.mean c.1 c.2) k =
      (P.mean c.1 c.2 : ℝ) ^ k * exp (-(P.mean c.1 c.2 : ℝ)) / (k.factorial : ℝ) := by
  simp only [poissonLik]
  ring

/-- The structural branch of the joint mass. -/
private theorem latentMass_true {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) :
    latentMass P (c, k) true = (if k = 0 then (P.zeroProb c.1 c.2 : ℝ) else 0) := by
  simp [latentMass]

/-- The Poisson branch of the joint mass. -/
private theorem latentMass_false {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) :
    latentMass P (c, k) false =
      (1 - (P.zeroProb c.1 c.2 : ℝ)) * poissonLik (P.mean c.1 c.2) k := by
  simp [latentMass]

/-- The EM marginal at an observation is the cell mass. -/
private theorem marginal_eq_cellMass {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass P (c, k) =
      (P.cellLaw c.1 c.2).real {k} := by
  have hcell : P.cellLaw c.1 c.2 = zipMeasure (P.zeroProb c.1 c.2) (P.mean c.1 c.2) := rfl
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal,
    Fintype.sum_bool, latentMass_true, latentMass_false, hcell, zipMeasure_real_singleton]

/-- The cell enumerated by the EM data at index `t`. -/
private noncomputable def emCell {n m : ℕ} (S : Finset (Fin n × Fin m))
    (t : Fin (Fintype.card S)) :
    Fin n × Fin m :=
  ((Fintype.equivFin S).symm t).val

/-- The EM data enumeration, applied. -/
private theorem emData_apply {n m : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (t : Fin (Fintype.card S)) :
    emData A S t = (emCell S t, A (emCell S t)) :=
  rfl

/-- With at least one row, positive row totals force a positive median row total. -/
private theorem libraryMedian_pos {n m : ℕ} (A : Fin n × Fin m → ℕ)
    (hA : ∀ i, 0 < ∑ j, A (i, j)) (hn : 0 < n) : 0 < libraryMedian A := by
  have hy1 : ∀ i : Fin n, (1 : ℝ) ≤ ((∑ j, A (i, j) : ℕ) : ℝ) := by
    intro i
    have h : 1 ≤ ∑ j, A (i, j) := hA i
    exact_mod_cast h
  have hy0 : ∀ i : Fin n, (0 : ℝ) ≤ ((∑ j, A (i, j) : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  set B : ℝ := ∑ i, ((∑ j, A (i, j) : ℕ) : ℝ) with hB
  have hle : ∀ i : Fin n, ((∑ j, A (i, j) : ℕ) : ℝ) ≤ B := by
    intro i
    exact Finset.single_le_sum (fun i _ => hy0 i) (Finset.mem_univ i)
  have hup : sampleMedian (fun i => ((∑ j, A (i, j) : ℕ) : ℝ)) ∈ Set.Icc (1 : ℝ) B := by
    apply MathlibExt.Probability.MedianOfMeans.sampleMedian_mem_Icc
    have hempty : Finset.filter
        (fun i => ((∑ j, A (i, j) : ℕ) : ℝ) ∉ Set.Icc (1 : ℝ) B) Finset.univ = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hcon => hcon ⟨hy1 i, hle i⟩
    simp only [hempty, Finset.card_empty, mul_zero]
    exact hn
  have hlow : sampleMedian (fun i => -((∑ j, A (i, j) : ℕ) : ℝ)) ∈ Set.Icc (-B) (-1) := by
    apply MathlibExt.Probability.MedianOfMeans.sampleMedian_mem_Icc
    have hempty : Finset.filter
        (fun i => -((∑ j, A (i, j) : ℕ) : ℝ) ∉ Set.Icc (-B) (-1)) Finset.univ = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ hcon => by
        have h1 : (-B : ℝ) ≤ -((∑ j, A (i, j) : ℕ) : ℝ) := by
          have h := hle i
          linarith
        have h2 : -((∑ j, A (i, j) : ℕ) : ℝ) ≤ (-1 : ℝ) := by
          have h := hy1 i
          linarith
        exact hcon ⟨h1, h2⟩
    simp only [hempty, Finset.card_empty, mul_zero]
    exact hn
  have h1 := hup.1
  have h2 := hlow.2
  simp only [libraryMedian]
  linarith

/-- The EM log-likelihood is the masked sum of log cell masses. -/
private theorem logLik_eq_sum_log_cellMass {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (P : Parameters n m K) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass (emData A S)
        P =
      ∑ c ∈ S, log ((P.cellLaw c.1 c.2).real {A c}) := by
  have hterm : ∀ t : Fin (Fintype.card S),
      log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass P
          (emData A S t)) =
        log ((P.cellLaw (emCell S t).1 (emCell S t).2).real {A (emCell S t)}) := by
    intro t
    rw [emData_apply, marginal_eq_cellMass]
  have hsum : Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass
        (emData A S) P =
      ∑ t : Fin (Fintype.card S),
        log ((P.cellLaw (emCell S t).1 (emCell S t).2).real {A (emCell S t)}) := by
    simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik, hterm]
  have hreindex : (∑ t : Fin (Fintype.card S),
        log ((P.cellLaw (emCell S t).1 (emCell S t).2).real {A (emCell S t)})) =
      ∑ s : ↥S, log ((P.cellLaw s.val.1 s.val.2).real {A s.val}) :=
    Fintype.sum_equiv (Fintype.equivFin S).symm _ _ (fun t => rfl)
  have hattach : (∑ s : ↥S, log ((P.cellLaw s.val.1 s.val.2).real {A s.val})) =
      ∑ c ∈ S, log ((P.cellLaw c.1 c.2).real {A c}) := by
    have h := Finset.sum_attach S (fun c => log ((P.cellLaw c.1 c.2).real {A c}))
    rw [Finset.univ_eq_attach]
    exact h
  rw [hsum, hreindex, hattach]

/-- The log masked likelihood is the EM log-likelihood. -/
private theorem log_maskedLikelihood_eq_logLik {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (P : Parameters n m K) :
    log (maskedLikelihood A S P) =
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass (emData A S)
        P := by
  rw [logLik_eq_sum_log_cellMass]
  simp only [maskedLikelihood]
  rw [Real.log_prod (fun c _ => ne_of_gt (cellMass_pos P c (A c)))]

/-- The masked likelihood is positive. -/
private theorem maskedLikelihood_pos {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (P : Parameters n m K) : 0 < maskedLikelihood A S P :=
  Finset.prod_pos fun c _ => cellMass_pos P c (A c)

/-- The masked likelihood is at most one. -/
private theorem maskedLikelihood_le_one {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (P : Parameters n m K) : maskedLikelihood A S P ≤ 1 :=
  Finset.prod_le_one₀ (fun c _ => (cellMass_pos P c (A c)).le)
    (fun c _ => cellMass_le_one P c (A c))

/-- At a positive count the structural branch vanishes. -/
private theorem latentMass_true_eq_zero {n m K : ℕ} (P : Parameters n m K)
    (c : Fin n × Fin m) (k : ℕ) (hk0 : k ≠ 0) : latentMass P (c, k) true = 0 := by
  rw [latentMass_true]
  simp [hk0]

/-- At a positive count the marginal is the Poisson branch. -/
private theorem marginal_eq_false_branch {n m K : ℕ} (P : Parameters n m K)
    (c : Fin n × Fin m) (k : ℕ) (hk0 : k ≠ 0) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass P (c, k) =
      latentMass P (c, k) false := by
  have hsum : (∑ z, latentMass P (c, k) z) = latentMass P (c, k) false := by
    simp only [Fintype.sum_bool, latentMass_true_eq_zero P c k hk0, zero_add]
  exact hsum

/-- At a positive count the structural posterior is zero. -/
private theorem posterior_true_eq_zero {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) (hk0 : k ≠ 0) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass P (c, k)
        true = 0 := by
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior,
    latentMass_true_eq_zero P c k hk0, zero_div]

/-- The Poisson branch of the joint mass is positive. -/
private theorem latentMass_false_pos {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) : 0 < latentMass P (c, k) false := by
  rw [latentMass_false]
  exact mul_pos (sub_pos.mpr (zeroProb_lt_one P c.1 c.2))
    (MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLik_pos
      (mean_pos P c.1 c.2) k)

/-- At a positive count the Poisson posterior is one. -/
private theorem posterior_false_eq_one {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) (hk0 : k ≠ 0) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass P (c, k)
        false = 1 := by
  have hF := latentMass_false_pos P c k
  simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior,
    marginal_eq_false_branch P c k hk0]
  exact div_self (ne_of_gt hF)

/-- At a zero count the structural branch is positive. -/
private theorem latentMass_true_pos_of_eq_zero {n m K : ℕ} (P : Parameters n m K)
    (c : Fin n × Fin m) (k : ℕ) (hk0 : k = 0) : 0 < latentMass P (c, k) true := by
  simp only [latentMass_true]
  split_ifs
  exact zeroProb_pos P c.1 c.2

/-- Per-observation Gibbs inequality for the ZIPFA joint. The proof adapts
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ_sub_le_logLik_sub` and
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik_le_of_emQ_le` to a joint
that vanishes on the structural branch at positive counts, where their positivity hypothesis
does not hold. -/
private theorem gibbs_cell {n m K : ℕ} (P Q : Parameters n m K) (c : Fin n × Fin m)
    (k : ℕ) :
    (∑ z, Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass P
          (c, k) z *
        (log (latentMass Q (c, k) z) -
          log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
            latentMass P (c, k) z))) ≤
      log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass Q
        (c, k)) := by
  by_cases hk0 : k = 0
  · have hQpos : ∀ z, 0 < latentMass Q (c, k) z := by
      intro z
      cases z
      · exact latentMass_false_pos Q c k
      · exact latentMass_true_pos_of_eq_zero Q c k hk0
    have hPnonneg : ∀ z, 0 ≤ latentMass P (c, k) z := by
      intro z
      cases z
      · exact (latentMass_false_pos P c k).le
      · exact (latentMass_true_pos_of_eq_zero P c k hk0).le
    have hMpos : 0 < Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal
        latentMass P (c, k) := by
      rw [marginal_eq_cellMass]
      exact cellMass_pos P c k
    have hq : MathlibExt.Probability.FiniteDist.IsDist
        (fun z => Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
          latentMass P (c, k) z) := by
      refine ⟨?_, ?_⟩
      · intro z
        simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior]
        exact div_nonneg (hPnonneg z) hMpos.le
      · simp only [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior]
        rw [← Finset.sum_div]
        have hm : (∑ z, latentMass P (c, k) z) =
            Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass P
              (c, k) := rfl
        rw [hm]
        exact div_self (ne_of_gt hMpos)
    exact Cslib.MachineLearning.LatentVariable.ExpectationMaximization.sum_mul_log_sub_le
      hQpos hq
  · have hqT := posterior_true_eq_zero P c k hk0
    have hqF := posterior_false_eq_one P c k hk0
    have hMQ : Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass
        Q (c, k) = latentMass Q (c, k) false :=
      marginal_eq_false_branch Q c k hk0
    have hcomp : (∑ z, Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
            latentMass P (c, k) z *
          (log (latentMass Q (c, k) z) -
            log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
              latentMass P (c, k) z))) =
        log (latentMass Q (c, k) false) := by
      simp only [Fintype.sum_bool, hqT, hqF, zero_mul, one_mul, log_one, sub_zero, zero_add]
    rw [hcomp, hMQ]

/-- Per-observation tightness for the ZIPFA joint. The proof adapts
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ_sub_le_logLik_sub` and
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik_le_of_emQ_le` to a joint
that vanishes on the structural branch at positive counts, where their positivity hypothesis
does not hold. -/
private theorem tight_cell {n m K : ℕ} (P : Parameters n m K) (c : Fin n × Fin m) (k : ℕ) :
    (∑ z, Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass P
          (c, k) z *
        (log (latentMass P (c, k) z) -
          log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
            latentMass P (c, k) z))) =
      log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass P
        (c, k)) := by
  by_cases hk0 : k = 0
  · have hPpos : ∀ z, 0 < latentMass P (c, k) z := by
      intro z
      cases z
      · exact latentMass_false_pos P c k
      · exact latentMass_true_pos_of_eq_zero P c k hk0
    exact Cslib.MachineLearning.LatentVariable.ExpectationMaximization.sum_div_mul_log_sub hPpos
  · have hqT := posterior_true_eq_zero P c k hk0
    have hqF := posterior_false_eq_one P c k hk0
    have hMP : Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass
        P (c, k) = latentMass P (c, k) false :=
      marginal_eq_false_branch P c k hk0
    have hcomp : (∑ z, Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
            latentMass P (c, k) z *
          (log (latentMass P (c, k) z) -
            log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
              latentMass P (c, k) z))) =
        log (latentMass P (c, k) false) := by
      simp only [Fintype.sum_bool, hqT, hqF, zero_mul, one_mul, log_one, sub_zero, zero_add]
    rw [hcomp, hMP]

/-- A generalized EM step does not decrease the log-likelihood. The proof adapts
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ_sub_le_logLik_sub` and
`Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik_le_of_emQ_le` to a joint
that vanishes on the structural branch at positive counts, where their positivity hypothesis
does not hold. -/
private theorem logLik_le_of_emStep {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K)
    (h : emStep A S fixScores P Q) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass (emData A S)
        P ≤
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass
        (emData A S) Q := by
  have hGibbs : ∀ t : Fin (Fintype.card S),
      (∑ z, Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass P
            (emData A S t) z *
          (log (latentMass Q (emData A S t) z) -
            log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
              latentMass P (emData A S t) z))) ≤
        log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass Q
          (emData A S t)) := by
    intro t
    rw [emData_apply]
    exact gibbs_cell P Q (emCell S t) (A (emCell S t))
  have hTight : ∀ t : Fin (Fintype.card S),
      (∑ z, Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior latentMass P
            (emData A S t) z *
          (log (latentMass P (emData A S t) z) -
            log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
              latentMass P (emData A S t) z))) =
        log (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.marginal latentMass P
          (emData A S t)) := by
    intro t
    rw [emData_apply]
    exact tight_cell P (emCell S t) (A (emCell S t))
  have hElbo_le : Cslib.MachineLearning.LatentVariable.ExpectationMaximization.elbo latentMass
        (emData A S) Q
        (fun t => Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
          latentMass P (emData A S t)) ≤
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass
        (emData A S) Q :=
    Finset.sum_le_sum fun t _ => hGibbs t
  have hElbo_eq : Cslib.MachineLearning.LatentVariable.ExpectationMaximization.elbo latentMass
        (emData A S) P
        (fun t => Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
          latentMass P (emData A S t)) =
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass
        (emData A S) P :=
    Finset.sum_congr rfl fun t _ => hTight t
  rw [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.elbo_posterior_eq] at hElbo_le
  rw [Cslib.MachineLearning.LatentVariable.ExpectationMaximization.elbo_posterior_eq] at hElbo_eq
  have hQ := h.2.2
  linarith

/-- Offsets are preserved along a regression run. -/
private theorem offset_of_regressionEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K)
    (h : regressionEM A S fixScores P Q) : Q.offset = P.offset := by
  obtain ⟨T, path, hTpos, h0, hT, hstep⟩ := h
  have hpres : ∀ s ≤ T, (path s).offset = (path 0).offset := by
    intro s
    induction s with
    | zero =>
      intro
      rfl
    | succ s ih =>
      intro hs
      have hsT : s < T := by omega
      have hss : s ≤ T := by omega
      exact ((hstep s hsT).1).trans (ih hss)
  have hTT : (path T).offset = (path 0).offset := hpres T (le_rfl)
  rw [hT, h0] at hTT
  exact hTT

/-- Log-likelihood is monotone along a regression run. -/
private theorem logLik_le_of_regressionEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K)
    (h : regressionEM A S fixScores P Q) :
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass (emData A S)
        P ≤
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass
        (emData A S) Q := by
  obtain ⟨T, path, hTpos, h0, hT, hstep⟩ := h
  have hmono : ∀ s ≤ T,
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass (emData A S)
          (path 0) ≤
        Cslib.MachineLearning.LatentVariable.ExpectationMaximization.logLik latentMass
          (emData A S) (path s) := by
    intro s
    induction s with
    | zero =>
      intro
      exact le_rfl
    | succ s ih =>
      intro hs
      have hsT : s < T := by omega
      have hss : s ≤ T := by omega
      exact (ih hss).trans
        (logLik_le_of_emStep A S fixScores (path s) (path (s + 1)) (hstep s hsT))
  have hTT := hmono T (le_rfl)
  rw [hT, h0] at hTT
  exact hTT

/-- Masked likelihood is monotone along a regression run. -/
private theorem maskedLikelihood_le_of_regressionEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K)
    (h : regressionEM A S fixScores P Q) :
    maskedLikelihood A S P ≤ maskedLikelihood A S Q := by
  have hPpos := maskedLikelihood_pos A S P
  have hQpos := maskedLikelihood_pos A S Q
  have hlog : log (maskedLikelihood A S P) ≤ log (maskedLikelihood A S Q) := by
    rw [log_maskedLikelihood_eq_logLik, log_maskedLikelihood_eq_logLik]
    exact logLik_le_of_regressionEM A S fixScores P Q h
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hPpos, Real.exp_log hQpos] at hexp
  exact hexp

/-- The fixed block trivially agrees with itself. -/
private theorem block_self_eq {n m K : ℕ} (P : Parameters n m K) (fixScores : Bool) :
    (if fixScores then P.scores = P.scores else P.loadings = P.loadings) := by
  cases fixScores <;> simp

/-- The structural-zero probability in exponential form. -/
private theorem zeroProb_eq_one_div {n m K : ℕ} (P : Parameters n m K) (i : Fin n)
    (j : Fin m) :
    (P.zeroProb i j : ℝ) = 1 / (1 + exp (P.logRate i j) ^ P.shape) := by
  have hsig : (P.zeroProb i j : ℝ) = Real.sigmoid (-(P.shape * P.logRate i j)) := rfl
  have hrpow : exp (P.logRate i j) ^ P.shape = exp (P.logRate i j * P.shape) := by
    rw [Real.rpow_def_of_pos (exp_pos _) _, Real.log_exp]
  rw [hsig, Real.sigmoid_def, hrpow, neg_neg, mul_comm P.shape (P.logRate i j), one_div]

/-- The mapped cell law is the real mixture. -/
private theorem map_cellLaw_eq {n m K : ℕ} (P : Parameters n m K) (i : Fin n) (j : Fin m) :
    (P.cellLaw i j).map (Nat.cast : ℕ → ℝ) =
      ENNReal.ofReal (P.zeroProb i j : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - (P.zeroProb i j : ℝ)) •
          (poissonProbMeasure (P.mean i j) : Measure ℝ) := by
  have hpois : (poissonProbMeasure (P.mean i j) : Measure ℝ) =
      (poissonMeasure (P.mean i j)).map (Nat.cast : ℕ → ℝ) := rfl
  rw [hpois]
  have hcell : P.cellLaw i j =
      ENNReal.ofReal (P.zeroProb i j : ℝ) • Measure.dirac (0 : ℕ) +
        ENNReal.ofReal (1 - (P.zeroProb i j : ℝ)) • poissonMeasure (P.mean i j) := rfl
  rw [hcell, Measure.map_add _ _ measurable_from_nat,
    Measure.map_smul _ measurable_from_nat.aemeasurable,
    Measure.map_smul _ measurable_from_nat.aemeasurable, Measure.map_dirac' measurable_from_nat]
  simp only [Nat.cast_zero]

/-- The zero-probability curve is strictly decreasing. -/
private theorem strictAnti_one_div {n m K : ℕ} (P : Parameters n m K) :
    StrictAnti (fun x : ℝ => 1 / (1 + exp x ^ P.shape)) := by
  intro a b hab
  have hτ := P.shape_pos
  have hexp : exp a < exp b := Real.exp_lt_exp.mpr hab
  have hrpow : exp a ^ P.shape < exp b ^ P.shape :=
    Real.rpow_lt_rpow (exp_pos a).le hexp hτ
  have hpos : (0 : ℝ) < 1 + exp a ^ P.shape := by
    have h := Real.rpow_pos_of_pos (exp_pos a) (P.shape)
    linarith
  have hlt : (1 : ℝ) + exp a ^ P.shape < 1 + exp b ^ P.shape := by linarith [hrpow]
  exact one_div_lt_one_div_of_lt hpos hlt

/-- **ZIPFA model and alternating EM fitting.** Let `A` be an `n × m` array of read counts
(sample `i`, taxon `j`) whose row totals `∑ⱼ A(i, j)` are all positive, and let `P` be ZIPFA
parameters with `K` factors: sample scores `U` (`n × K`), taxon loadings `V` (`m × K`), a shape
`τ` and library sizes `Nᵢ`, which are the row totals divided by `libraryMedian A`, the median
of the row totals (the average of the two middle totals for an even number of rows). Then that
median is positive, `K` is below both `n` and `m`, `τ` is positive and every `Nᵢ` is positive.
In each cell `(i, j)` the log-rate is `∑ₖ Uᵢₖ Vⱼₖ`, the rate `λᵢⱼ` is its exponential and the
mean is `μᵢⱼ = Nᵢ λᵢⱼ`, so the log-mean is `log Nᵢ` plus the log-rate; the log-odds of a
structural zero is `-τ` times the log-rate, so the structural-zero probability is
`pᵢⱼ = 1 / (1 + λᵢⱼ ^ τ)`; the cell law is the mixture of a point mass at zero with weight `pᵢⱼ`
and the Poisson law of mean `μᵢⱼ` with weight `1 - pᵢⱼ`, and a zero is observed with
probability `pᵢⱼ + (1 - pᵢⱼ) e ^ (-μᵢⱼ)`. The map `x ↦ 1 / (1 + (e ^ x) ^ τ)` is strictly
decreasing. The count law is the product of the cell laws; its mass at `A` is
`∏ᵢⱼ (pᵢⱼ [A(i, j) = 0] + (1 - pᵢⱼ) μᵢⱼ ^ A(i, j) e ^ (-μᵢⱼ) / A(i, j)!)`, where
`[A(i, j) = 0]` is `1` if `A(i, j) = 0` and `0` otherwise, and it equals the masked likelihood
over all cells.

For every cell set `S` and fixed block, parameters with the same library sizes and fixed block
that maximize the block EM objective `emQ` give a generalized EM step. Along every alternating fit
from `P` whose blocks are runs of generalized EM steps, beginning with scores fixed, the library
sizes stay fixed and the masked likelihood over `S` never decreases, lies in `(0, 1]` and
converges to a limit in `[0, 1]`.

Source: T. Xu, R. T. Demmer and G. Li, "Zero-inflated Poisson factor model with application to
microbiome read counts", Biometrics, <https://doi.org/10.1111/biom.13272> (PMC7594114): Section 2.1
and equation (1) for the model and likelihood, and Section 2.2 for the alternating maximization
of the likelihood. The generalized-EM, masked-likelihood form is derived here. -/
public theorem zipfa_model_and_fitting {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (hA : ∀ i, 0 < ∑ j, A (i, j)) (P : Parameters n m K)
    (hOffset : ∀ i, (P.offset i : ℝ) = ((∑ j, A (i, j) : ℕ) : ℝ) / libraryMedian A) :
    0 < libraryMedian A ∧
    K < min n m ∧ 0 < P.shape ∧
    (∀ i, 0 < (P.offset i : ℝ) ∧ exp (log (P.offset i : ℝ)) = P.offset i) ∧
    (∀ i j,
      log (exp (P.logRate i j)) = ∑ k, P.scores i k * P.loadings j k ∧
      log (P.mean i j : ℝ) = log (P.offset i : ℝ) + P.logRate i j ∧
      log ((P.zeroProb i j : ℝ) / (1 - (P.zeroProb i j : ℝ))) =
        -(P.shape * P.logRate i j) ∧
      (P.zeroProb i j : ℝ) = 1 / (1 + exp (P.logRate i j) ^ P.shape) ∧
      (P.cellLaw i j).map (Nat.cast : ℕ → ℝ) =
        ENNReal.ofReal (P.zeroProb i j : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - (P.zeroProb i j : ℝ)) •
          (poissonProbMeasure (P.mean i j) : Measure ℝ) ∧
      (P.cellLaw i j).real {0} = (P.zeroProb i j : ℝ) +
        (1 - (P.zeroProb i j : ℝ)) * exp (-(P.mean i j : ℝ))) ∧
    StrictAnti (fun x : ℝ => 1 / (1 + exp x ^ P.shape)) ∧
    P.countLaw = Measure.pi (fun c : Fin n × Fin m => P.cellLaw c.1 c.2) ∧
    P.countLaw.real {A} = ∏ c : Fin n × Fin m,
      ((if A c = 0 then (P.zeroProb c.1 c.2 : ℝ) else 0) +
        (1 - (P.zeroProb c.1 c.2 : ℝ)) *
          ((P.mean c.1 c.2 : ℝ) ^ A c * exp (-(P.mean c.1 c.2 : ℝ)) / (A c).factorial)) ∧
    maskedLikelihood A Finset.univ P = P.countLaw.real {A} ∧
    (∀ (S : Finset (Fin n × Fin m)) (fixScores : Bool) (Q : Parameters n m K),
      Q.offset = P.offset →
      (if fixScores then Q.scores = P.scores else Q.loadings = P.loadings) →
      (∀ R : Parameters n m K, R.offset = P.offset →
        (if fixScores then R.scores = P.scores else R.loadings = P.loadings) →
        Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
          latentMass (emData A S) R P ≤
        Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
          latentMass (emData A S) Q P) → emStep A S fixScores P Q) ∧
    (∀ (S : Finset (Fin n × Fin m)) (path : ℕ → Parameters n m K),
      path 0 = P → alternatingEM A S path →
        (∀ t, (path t).offset = P.offset) ∧
        Monotone (fun t => maskedLikelihood A S (path t)) ∧
        (∀ t, 0 < maskedLikelihood A S (path t) ∧ maskedLikelihood A S (path t) ≤ 1) ∧
        ∃ L ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun t => maskedLikelihood A S (path t)) atTop (𝓝 L)) := by
  have hmed : 0 < libraryMedian A :=
    libraryMedian_pos A hA (by have := P.dimension_lt; omega)
  have hOffPos : ∀ i, 0 < (P.offset i : ℝ) := fun i => by
    rw [hOffset i]
    exact div_pos (Nat.cast_pos.mpr (hA i)) hmed
  have hcount : P.countLaw.real {A} = ∏ c : Fin n × Fin m,
      ((if A c = 0 then (P.zeroProb c.1 c.2 : ℝ) else 0) +
        (1 - (P.zeroProb c.1 c.2 : ℝ)) *
          ((P.mean c.1 c.2 : ℝ) ^ A c * exp (-(P.mean c.1 c.2 : ℝ)) / (A c).factorial)) := by
    rw [Parameters.countLaw_real_singleton]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [poissonLik_eq]
  refine ⟨hmed, P.dimension_lt, P.shape_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨hOffPos i, Real.exp_log (hOffPos i)⟩
  · intro i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Real.log_exp _
    · have ho : (P.offset i : ℝ) ≠ 0 := ne_of_gt (offset_pos_real P i)
      have he : exp (P.logRate i j) ≠ 0 := Real.exp_ne_zero _
      have hmean : (P.mean i j : ℝ) = (P.offset i : ℝ) * exp (P.logRate i j) :=
        NNReal.coe_mul _ _
      rw [hmean, Real.log_mul ho he, Real.log_exp]
    · exact Parameters.log_odds_zeroProb P i j
    · exact zeroProb_eq_one_div P i j
    · exact map_cellLaw_eq P i j
    · exact zipMeasure_real_zero (P.zeroProb i j) (P.mean i j)
  · exact strictAnti_one_div P
  · rfl
  · exact hcount
  · rw [hcount]
    simp only [maskedLikelihood]
    refine Finset.prod_congr rfl fun c _ => ?_
    have h := zipMeasure_real_singleton (P.zeroProb c.1 c.2) (P.mean c.1 c.2) (A c)
    have hcell : P.cellLaw c.1 c.2 = zipMeasure (P.zeroProb c.1 c.2) (P.mean c.1 c.2) := rfl
    rw [hcell, h, poissonLik_eq]
  · intro S fixScores Q hQoff hQfix hmax
    refine ⟨hQoff, hQfix, ?_⟩
    exact hmax P rfl (block_self_eq P fixScores)
  · intro S path h0 halt
    have hoff : ∀ t, (path t).offset = P.offset := by
      intro t
      induction t with
      | zero => rw [h0]
      | succ t ih =>
        have hstep : (path (t + 1)).offset = (path t).offset :=
          offset_of_regressionEM A S _ _ _ (halt t)
        rw [hstep, ih]
    have hmono : Monotone (fun t => maskedLikelihood A S (path t)) := by
      apply monotone_nat_of_le_succ
      intro t
      exact maskedLikelihood_le_of_regressionEM A S _ _ _ (halt t)
    have hbdd : ∀ t, 0 < maskedLikelihood A S (path t) ∧
        maskedLikelihood A S (path t) ≤ 1 :=
      fun t => ⟨maskedLikelihood_pos A S (path t), maskedLikelihood_le_one A S (path t)⟩
    have hconv : ∃ L ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun t => maskedLikelihood A S (path t)) atTop (𝓝 L) := by
      have hbddAbove : BddAbove (Set.range (fun t => maskedLikelihood A S (path t))) := by
        refine ⟨1, ?_⟩
        rintro y ⟨t, rfl⟩
        exact (hbdd t).2
      refine ⟨_, ⟨?_, ?_⟩, tendsto_atTop_ciSup hmono hbddAbove⟩
      · have h0' : (0 : ℝ) ≤ maskedLikelihood A S (path 0) := (hbdd 0).1.le
        exact le_trans h0' (le_ciSup hbddAbove 0)
      · exact ciSup_le fun t => (hbdd t).2
    exact ⟨hoff, hmono, hbdd, hconv⟩

end WantedExt.Biology.Omics.ZIPFAWanted
