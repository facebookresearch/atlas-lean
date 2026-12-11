/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DecisionMaking.DecisionEstimationCoefficient

/-!
# Tests for `CSLibExt.MachineLearning.DecisionMaking.DecisionEstimationCoefficient`

The two-armed Bernoulli bandit with success probabilities `1/4` and `3/4`, as a model with no
observations, has bounded means and the optimal arm `1`.

* It is a mixture of models in the class it forms alone, and every such mixture has its laws.
* Relative to itself, the class it forms alone has decision-estimation coefficient `0` at every
  scale: playing arm `1` costs nothing, and no distribution over arms has negative payoff. So does
  the class itself, the supremum over its mixtures.
* The payoff is integrable against every finite measure on the two arms.
-/

namespace CSLibExtTest.MachineLearning.DecisionMaking.DecisionEstimationCoefficient

open MeasureTheory ProbabilityTheory Cslib.MachineLearning Cslib.MachineLearning.DecisionMaking
open MathlibExt.Probability.HellingerDistance
open scoped NNReal ENNReal

/-- The success probabilities of the two arms. -/
noncomputable def q : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem q_mem (i : Fin 2) : 0 ≤ q i ∧ q i ≤ 1 := by
  fin_cases i <;> norm_num [q]

/-- The Bernoulli law with success probability `q i`, on `ℝ`. -/
noncomputable def bern (i : Fin 2) : Measure ℝ :=
  ENNReal.ofReal (q i) • Measure.dirac 1 + ENNReal.ofReal (1 - q i) • Measure.dirac 0

instance (i : Fin 2) : IsProbabilityMeasure (bern i) := by
  constructor
  simp only [bern, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (q_mem i).1 (sub_nonneg.2 (q_mem i).2)]
  simp

/-- The two-armed Bernoulli bandit. -/
noncomputable def ν : Bandit.StochasticBandit 2 where
  law := bern
  isProbabilityMeasure_law := inferInstance

/-- It is a model with decisions the two arms and no observations. -/
noncomputable abbrev M : Model (Fin 2) Unit := ofBandit ν

theorem meanReward_M (i : Fin 2) : M.meanReward i = q i := by
  rw [meanReward_ofBandit]
  have h1 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (q i) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h0 : Integrable (fun x : ℝ => x) (ENNReal.ofReal (1 - q i) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  change ∫ x, x ∂bern i = q i
  rw [bern, integral_add_measure h1 h0, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (q_mem i).1]
  simp

theorem hasBoundedMeans_M : M.HasBoundedMeans := fun i => by
  refine ⟨?_, by rw [meanReward_M]; exact q_mem i⟩
  have hb : Integrable (fun x : ℝ => x) (bern i) :=
    Integrable.add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp))
  simp only [M, ofBandit, Kernel.map_apply _ (by fun_prop : Measurable fun x : ℝ => (x, ())),
    Bandit.StochasticBandit.armKernel_apply]
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  exact hb

theorem isOptimalDecision_one : M.IsOptimalDecision 1 := fun i => by
  rw [meanReward_M, meanReward_M]
  fin_cases i <;> norm_num [q]

-- The model is a mixture of models in the class it forms alone.
theorem mem_mixtures : M ∈ mixtures ({M} : Set (Model (Fin 2) Unit)) :=
  ⟨1, fun _ => 1, fun _ => M, fun _ => rfl, by simp, fun π => by simp⟩

-- Every mixture of models in that class has the laws of the model.
theorem kernel_eq_of_mem_mixtures {M' : Model (Fin 2) Unit}
    (hM' : M' ∈ mixtures ({M} : Set (Model (Fin 2) Unit))) (π : Fin 2) :
    M'.kernel π = M.kernel π := by
  obtain ⟨n, w, Ms, hMs, hw, hk⟩ := hM'
  have hMs' : ∀ i, Ms i = M := fun i => hMs i
  have hw' : ∑ i, (w i : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofNNReal_finsetSum, hw, ENNReal.coe_one]
  rw [hk π]
  simp only [hMs']
  rw [← Finset.sum_smul, hw', one_smul]

-- Relative to a reference model with the same laws, the payoff is the regret of the decision.
theorem decRef_eq_zero_of_kernel_eq (γ : ℝ) {M' : Model (Fin 2) Unit}
    (hk : ∀ π, M'.kernel π = M.kernel π) :
    decRef γ ({M} : Set (Model (Fin 2) Unit)) M' = 0 := by
  have hbdd : BddAbove (Set.range M.meanReward) :=
    ⟨1, Set.forall_mem_range.2 fun π => (hasBoundedMeans_M π).2.2⟩
  have hsup : (⨆ π, M.meanReward π) = M.meanReward 1 :=
    M.iSup_meanReward_eq isOptimalDecision_one
  have hinner : ∀ p : ProbabilityMeasure (Fin 2),
      (⨆ M'' : ({M} : Set (Model (Fin 2) Unit)),
        ∫ π, ((⨆ π', (M'' : Model (Fin 2) Unit).meanReward π') -
          (M'' : Model (Fin 2) Unit).meanReward π -
          γ * (2 * hellingerDist ((M'' : Model (Fin 2) Unit).kernel π) (M'.kernel π) ^ 2))
          ∂(p : Measure (Fin 2))) =
      ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p : Measure (Fin 2)) := by
    intro p
    rw [ciSup_unique]
    refine integral_congr_ae (Filter.Eventually.of_forall fun π => ?_)
    change (⨆ π', M.meanReward π') - M.meanReward π -
      γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2) = _
    rw [hk π, hellingerDist_self]
    ring
  have hnonneg : ∀ p : ProbabilityMeasure (Fin 2),
      0 ≤ ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p : Measure (Fin 2)) :=
    fun p => integral_nonneg fun π => sub_nonneg.2 (le_ciSup hbdd π)
  let p₀ : ProbabilityMeasure (Fin 2) := ⟨Measure.dirac 1, inferInstance⟩
  have hp₀ : ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(p₀ : Measure (Fin 2)) = 0 := by
    change ∫ π, ((⨆ π', M.meanReward π') - M.meanReward π) ∂(Measure.dirac (1 : Fin 2)) = 0
    rw [integral_dirac, hsup, sub_self]
  unfold decRef
  simp_rw [hinner]
  exact le_antisymm ((ciInf_le ⟨0, Set.forall_mem_range.2 hnonneg⟩ p₀).trans hp₀.le)
    (le_ciInf hnonneg)

-- Relative to itself, the class the model forms alone has coefficient `0` at every scale.
example (γ : ℝ) : decRef γ ({M} : Set (Model (Fin 2) Unit)) M = 0 :=
  decRef_eq_zero_of_kernel_eq γ fun _ => rfl

-- So does the class itself: every mixture of its models has the model's laws.
example (γ : ℝ) : dec γ ({M} : Set (Model (Fin 2) Unit)) = 0 := by
  have : Nonempty (mixtures ({M} : Set (Model (Fin 2) Unit))) := ⟨⟨M, mem_mixtures⟩⟩
  unfold dec
  simp_rw [fun M' : mixtures ({M} : Set (Model (Fin 2) Unit)) =>
    decRef_eq_zero_of_kernel_eq γ (kernel_eq_of_mem_mixtures M'.2)]
  exact ciSup_const

-- The payoff is integrable against every finite measure on the two arms.
example (M' : Model (Fin 2) Unit) (γ : ℝ) (p : Measure (Fin 2)) [IsFiniteMeasure p] :
    Integrable (fun π => (⨆ π', M.meanReward π') - M.meanReward π -
      γ * (2 * hellingerDist (M.kernel π) (M'.kernel π) ^ 2)) p :=
  integrable_payoff hasBoundedMeans_M M' γ p

end CSLibExtTest.MachineLearning.DecisionMaking.DecisionEstimationCoefficient
