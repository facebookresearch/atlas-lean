/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.LaiRobbins
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import CSLibExt.MachineLearning.UCB1.Regret
import CSLibExtTest.MachineLearning.Bandit.DivergenceDecompositionTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Tests for the Lai–Robbins asymptotic lower bound

* `d_inf`: the infimum of the empty set is `∞`, so `d_inf = ∞` when the class has no law of mean
  above `μ*`; for the unit-variance Gaussians, `d_inf(N(0, 1), 1) = 1/2`.
* The unit-variance Gaussian laws are probability measures with finite means, as the theorem
  requires of the class.
* Consistency with suboptimal arms: UCB1 is consistent over the class of the laws supported in
  `[0, 1]`, by its regret bound `R_n ≤ 8 ∑_{Δ_i > 0} log n / Δ_i + (1 + π² / 3) ∑_j Δ_j`.
* Clause (1) with a finite `d_inf`: on the two-armed bandit with Bernoulli arms of means `1/4` and
  `1/2`, the Bernoulli law of mean `3/4` is at finite relative entropy from the first arm, so
  `d_inf < ∞` and UCB1 has `liminf 𝔼[T_0(n)] / log n > 0`.
* Clause (1) in the contrapositive: on the two-armed bandit with arms `N(0, 1)` and `N(1, 1)`,
  `d_inf = 1/2` for the first arm, which the policy that always pulls the second arm never pulls;
  so that policy is not consistent over the unit-variance Gaussians.
* The Gaussian bound on the same bandit: every consistent policy over the unit-variance Gaussians
  has `liminf R_n / log n ≥ 2`.
-/

namespace CSLibExtTest.MachineLearning.Bandit.LaiRobbins

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset Asymptotics
open Cslib.MachineLearning.Bandit CSLibExtTest.MachineLearning.Bandit
open CSLibExtTest.MachineLearning.Bandit.DivergenceDecompositionTests
open unitInterval
open scoped ENNReal

/-- The unit-variance Gaussian laws `N(μ, 1)`, `μ ∈ ℝ`. -/
noncomputable abbrev gaussians : Set (Measure ℝ) := Set.range fun μ : ℝ ↦ gaussianReal μ 1

/-- With no law in the class, `d_inf = ∞`. -/
example (P : Measure ℝ) (μstar : ℝ) : dInf P μstar ∅ = ∞ := by
  simp [dInf]

/-- With only the point mass at `0` in the class, no law has mean above `1`, so `d_inf = ∞`. -/
example : dInf (Measure.dirac 0) 1 {Measure.dirac 0} = ∞ := by
  simp [dInf]

/-- For the unit-variance Gaussians, `d_inf(N(0, 1), 1) = (1 - 0)² / 2 = 1/2`. -/
example : dInf (gaussianReal 0 1) 1 gaussians = ENNReal.ofReal (1 / 2) := by
  rw [dInf_gaussianReal zero_le_one]
  norm_num

/-- The unit-variance Gaussian laws are probability measures with finite means. -/
theorem gaussians_hyp :
    ∀ P ∈ gaussians, IsProbabilityMeasure P ∧ Integrable (fun x : ℝ ↦ x) P := by
  rintro _ ⟨μ, rfl⟩
  refine ⟨inferInstance, ?_⟩
  have := memLp_id_gaussianReal (μ := μ) (v := 1) 1
  rw [ENNReal.coe_one, memLp_one_iff_integrable] at this
  exact this

/-! ### UCB1 is consistent over the laws supported in `[0, 1]` -/

/-- The probability measures on `ℝ` supported in `[0, 1]`. -/
def unitLaws : Set (Measure ℝ) :=
  {P | IsProbabilityMeasure P ∧ ∀ᵐ r ∂P, r ∈ Set.Icc (0 : ℝ) 1}

theorem integrable_of_mem_unitLaws {P : Measure ℝ} (hP : P ∈ unitLaws) :
    Integrable (fun x : ℝ ↦ x) P := by
  have := hP.1
  exact (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id (hP.2.mono fun r hr ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hr.1], hr.2⟩)

/-- UCB1 is consistent over the class of the laws supported in `[0, 1]`, for every number of
arms: its regret is `O(log n)`, which is `o(n ^ p)` for every `p > 0`. -/
theorem ucb1_consistent (K : ℕ) [NeZero K] :
    IsConsistent (fun _ : Fin K ↦ unitLaws) (Cslib.MachineLearning.UCB1.ucb1Policy K) := by
  intro ν hν p hp
  have hb : ∀ j, ∀ᵐ r ∂ν.law j, r ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ (hν j).2
  have hfin : ν.HasFiniteMeans := fun i ↦ integrable_of_mem_unitLaws (hν i)
  set A := 8 * ∑ i ∈ univ.filter (fun i ↦ ν.mean i < ν.maxMean), 1 / (ν.maxMean - ν.mean i)
  set B := (1 + Real.pi ^ 2 / 3) * ∑ j, (ν.maxMean - ν.mean j)
  have hup : ∀ n : ℕ, regret ν (Cslib.MachineLearning.UCB1.ucb1Policy K) n ≤
      A * Real.log n + B := fun n ↦ by
    refine (Cslib.MachineLearning.UCB1.regret_ucb1Policy_le ν hb n).trans (le_of_eq ?_)
    simp only [A, B, mul_assoc, sum_mul]
    congr 2
    exact sum_congr rfl fun i _ ↦ by ring
  have h1 : (fun n : ℕ ↦ Real.log n) =o[atTop] fun n ↦ (n : ℝ) ^ p :=
    (isLittleO_log_rpow_atTop hp).comp_tendsto tendsto_natCast_atTop_atTop
  have h2 : (fun _ : ℕ ↦ B) =o[atTop] fun n ↦ (n : ℝ) ^ p :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)))
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans_isLittleO
    ((h1.const_mul_left A).add h2)
  have h0 := regret_nonneg ν (Cslib.MachineLearning.UCB1.ucb1Policy K) hfin n
  rw [one_mul, Real.norm_of_nonneg h0]
  exact (hup n).trans (le_abs_self _)

/-! ### Clause (1) with a finite `d_inf`, on Bernoulli arms -/

/-- The law on `ℝ` of a reward `1` with probability `p` and `0` otherwise. -/
noncomputable abbrev ber (p : I) : Measure ℝ := bernoulliMeasure 1 0 p

theorem ber_mem_unitLaws (p : I) : ber p ∈ unitLaws := by
  refine ⟨inferInstance, ?_⟩
  rw [ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl (by simp) (by simp)

theorem integral_ber (p : I) : ∫ x, x ∂ber p = p := by
  rw [integral_bernoulliMeasure]
  simp

/-- For `0 < q < 1`, every Bernoulli law on `{0, 1}` is absolutely continuous with respect to
the Bernoulli law of mean `q`, which charges both points. -/
theorem ber_absolutelyContinuous (p : I) {q : I} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ber p ≪ ber q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  classical
  have hq : toNNReal q ≠ 0 := fun h ↦ by
    have := congrArg (fun x : NNReal ↦ (x : ℝ)) h
    simp only [coe_toNNReal, NNReal.coe_zero] at this
    linarith
  have hq' : toNNReal (σ q) ≠ 0 := fun h ↦ by
    have := congrArg (fun x : NNReal ↦ (x : ℝ)) h
    simp at this
    linarith
  rw [bernoulliMeasure_apply q hs] at h0
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (0 : ℝ) ∈ s <;> simp [h1, h2, hq, hq'] at h0
  exact bernoulliMeasure_apply_of_notMem_of_notMem p hs h1 h2

/-- The two-armed bandit with Bernoulli arms of means `1/4` and `1/2`. -/
noncomputable def berBandit : StochasticBandit 2 where
  law i := ber (if i = 0 then ⟨1 / 4, by norm_num, by norm_num⟩
    else ⟨1 / 2, by norm_num, by norm_num⟩)
  isProbabilityMeasure_law _ := inferInstance

theorem berBandit_mean (i : Fin 2) : berBandit.mean i = if i = 0 then 1 / 4 else 1 / 2 := by
  rw [StochasticBandit.mean]
  change ∫ x, x ∂ber _ = _
  rw [integral_ber]
  split_ifs <;> rfl

theorem berBandit_maxMean : berBandit.maxMean = 1 / 2 :=
  le_antisymm (sup'_le _ _ fun i _ ↦ by rw [berBandit_mean]; split_ifs <;> norm_num)
    (by simpa [berBandit_mean] using berBandit.mean_le_maxMean 1)

/-- On this bandit UCB1 pulls the suboptimal first arm at least `c log n` times in expectation
for some `c > 0`: `d_inf < ∞`, as the Bernoulli law of mean `3/4 > 1/2` is at finite relative
entropy from the first arm, so clause (1) gives a positive lower bound. -/
example : 0 < liminf (fun n : ℕ ↦ (∫⁻ h, (pullCount 0 h : ℝ≥0∞)
    ∂canonicalLaw berBandit (Cslib.MachineLearning.UCB1.ucb1Policy 2) n) /
      ENNReal.ofReal (Real.log n)) atTop := by
  have hν : ∀ i, berBandit.law i ∈ unitLaws := fun i ↦ ber_mem_unitLaws _
  have hsub : berBandit.mean 0 < berBandit.maxMean := by
    rw [berBandit_mean, berBandit_maxMean]
    norm_num
  have h := ((ucb1_consistent 2).le_liminf_div_log (fun _ P (hP : P ∈ unitLaws) ↦ hP.1)
    (fun ν hν i ↦ integrable_of_mem_unitLaws (hν i)) hν).1 0 hsub
  refine lt_of_lt_of_le ?_ h
  rw [ENNReal.inv_pos]
  set q : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have hD : klDiv (berBandit.law 0) (ber q) ≠ ∞ :=
    klDiv_ne_top (ber_absolutelyContinuous _ (by norm_num [q]) (by norm_num [q]))
      (integrable_bernoulliMeasure _ _ _ _)
  refine ne_top_of_le_ne_top hD (iInf₂_le_of_le (ber q) (ber_mem_unitLaws q)
    (iInf_le_of_le ?_ le_rfl))
  rw [berBandit_maxMean, integral_ber]
  norm_num [q]

/-! ### Clause (1) in the contrapositive -/

/-- The two-armed bandit with arms `N(0, 1)` and `N(1, 1)`. -/
noncomputable def gaussianBandit : StochasticBandit 2 where
  law i := gaussianReal (if i = 0 then 0 else 1) 1
  isProbabilityMeasure_law _ := inferInstance

/-- On the bandit with arms `N(0, 1)` and `N(1, 1)`, the first arm is suboptimal with
`d_inf = 1/2`, so clause (1) asks a consistent policy to pull it at least `2 log n` times in
expectation. The policy that always pulls the second arm never pulls it, so it is not consistent
over the unit-variance Gaussians. -/
example : ¬ IsConsistent (fun _ ↦ gaussians) (constPolicy (1 : Fin 2)) := by
  intro hπ
  have hν : ∀ i, gaussianBandit.law i ∈ gaussians := fun i ↦ ⟨_, rfl⟩
  have hmean : ∀ i, gaussianBandit.mean i = if i = 0 then 0 else 1 := fun i ↦
    integral_id_gaussianReal
  have hmax : gaussianBandit.maxMean = 1 :=
    le_antisymm (sup'_le _ _ fun i _ ↦ by rw [hmean]; split_ifs <;> norm_num)
      (by simpa [hmean] using gaussianBandit.mean_le_maxMean 1)
  have hsub : gaussianBandit.mean 0 < gaussianBandit.maxMean := by
    rw [hmean, hmax]
    norm_num
  have h := (hπ.le_liminf_div_log (fun _ P hP ↦ (gaussians_hyp P hP).1)
    (fun ν hν i ↦ (gaussians_hyp _ (hν i)).2) hν).1 0 hsub
  change (dInf (gaussianBandit.law 0) gaussianBandit.maxMean gaussians)⁻¹ ≤ _ at h
  -- The first arm is never pulled.
  have hT : ∀ n, ∫⁻ h, (pullCount 0 h : ℝ≥0∞) ∂canonicalLaw gaussianBandit (constPolicy 1) n = 0 :=
    fun n ↦ by
      rw [← (klDiv_canonicalLaw_eq_sum gaussianBandit gaussianBandit (constPolicy 1) n).2 0]
      simp [canonicalLaw_constPolicy_apply]
  simp only [hT, ENNReal.zero_div, liminf_const] at h
  rw [hmax, show gaussianBandit.law 0 = gaussianReal 0 1 from rfl,
    dInf_gaussianReal zero_le_one] at h
  simp at h

/-- On this bandit, every consistent policy over the unit-variance Gaussians has
`liminf R_n / log n ≥ 2 / Δ = 2`, the gap of the first arm being `Δ = 1`. -/
example (π : Policy 2) (hπ : IsConsistent (fun _ ↦ gaussians) π) :
    ENNReal.ofReal 2 ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (regret gaussianBandit π n) /
        ENNReal.ofReal (Real.log n)) atTop := by
  have hν : ∀ i, gaussianBandit.law i ∈ gaussians := fun i ↦ ⟨_, rfl⟩
  have h := ((hπ.le_liminf_div_log (fun _ P hP ↦ (gaussians_hyp P hP).1)
    (fun ν hν i ↦ (gaussians_hyp _ (hν i)).2) hν).2.2 fun _ ↦ rfl).2
  have hmean : ∀ i, gaussianBandit.mean i = if i = 0 then 0 else 1 := fun i ↦
    integral_id_gaussianReal
  have hmax : gaussianBandit.maxMean = 1 :=
    le_antisymm (sup'_le _ _ fun i _ ↦ by rw [hmean]; split_ifs <;> norm_num)
      (by simpa [hmean] using gaussianBandit.mean_le_maxMean 1)
  have hS : univ.filter (fun i ↦ gaussianBandit.mean i < gaussianBandit.maxMean) = {0} := by
    ext i
    fin_cases i <;> simp [hmean, hmax]
  rw [hS, sum_singleton, hmax, hmean] at h
  simpa using h

#print axioms Cslib.MachineLearning.Bandit.IsConsistent.le_liminf_div_log

end CSLibExtTest.MachineLearning.Bandit.LaiRobbins
