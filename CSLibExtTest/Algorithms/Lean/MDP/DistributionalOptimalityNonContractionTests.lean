/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.DistributionalOptimalityNonContraction

/-! # Regression checks for the non-contraction of distributional optimality operators

A greedy selection rule exists (a deterministic greedy policy for every return-distribution
function), so the theorem's hypotheses are satisfiable; at `ε = 1/4` its distances are `1/2` and
`1`. The example's pairs at `x₂` are terminal and those at `x₁` are not. A one-state MDP whose
only action ends the episode with reward `3` checks the operator and its formula on Borel sets.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.DistributionalOptimalityNonContractionTests

open TerminalMDP Simplex ReturnDistribution

-- A greedy selection rule: a deterministic greedy policy for each return-distribution function.
private noncomputable def greedyRule {S A : Type*} [Fintype A] [Nonempty A]
    (η : ReturnDistribution S A) : StochasticPolicy S A :=
  StochasticPolicy.ofDet (Classical.choose (exists_ofDet_mem_greedyPolicies η))

private theorem greedyRule_mem {S A : Type*} [Fintype A] [Nonempty A]
    (η : ReturnDistribution S A) : greedyRule η ∈ η.greedyPolicies :=
  (Classical.choose_spec (exists_ofDet_mem_greedyPolicies η)).2

-- At `ε = 1/4` the operator of the greedy rule moves the distance `1/2` to `1`.
example :
    maximalWasserstein 1 (perturbedReturns (1 / 4)) (optimalReturns (1 / 4)) =
        ENNReal.ofReal (1 / 2) ∧
      maximalWasserstein 1 ((twoStateExample (1 / 4)).optimalityOperator greedyRule
          (perturbedReturns (1 / 4)))
        ((twoStateExample (1 / 4)).optimalityOperator greedyRule (optimalReturns (1 / 4))) = 1 := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := optimalityOperator_not_nonexpansive (ε := 1 / 4)
    (by norm_num) (by norm_num) greedyRule (fun η _ => greedyRule_mem η)
  refine ⟨by rw [h1]; norm_num, ?_⟩
  rw [h2, h3, ENNReal.ofReal_one]

-- At `ε = 1/4` the optimality operator of the greedy rule is not a non-expansion.
example : ¬ ∀ η μ : ReturnDistribution (Fin 2) (Fin 2), η.HasFiniteMoment 1 →
    μ.HasFiniteMoment 1 →
      maximalWasserstein 1 ((twoStateExample (1 / 4)).optimalityOperator greedyRule η)
        ((twoStateExample (1 / 4)).optimalityOperator greedyRule μ) ≤
          maximalWasserstein 1 η μ :=
  ((optimalityOperator_not_nonexpansive (ε := 1 / 4) (by norm_num) (by norm_num) greedyRule
    (fun η _ => greedyRule_mem η)).2.2.2.2.2 (by norm_num)).2.1

-- The pairs at `x₂` are terminal: they give no next state.
example (ε : ℝ) (a : Fin 2) (x' : Fin 2) :
    (twoStateExample ε).rewardMeasure 1 a (Sum.inl x') = 0 := by
  fin_cases a
  · rw [rewardMeasure_of_law_eq_dirac (r := 0) (o₀ := Sum.inr ()) (by simp [twoStateExample])]
    simp
  · rw [rewardMeasure_of_law_eq_map (ν := twoPointLaw ε) (o₀ := Sum.inr ())
      (by simp [twoStateExample])]
    simp

-- The pairs at `x₁` are not terminal: their single transition leads to `x₂`.
example (ε : ℝ) (a : Fin 2) : ¬ (twoStateExample ε).IsTerminal 0 a := by
  unfold IsTerminal
  rw [← rewardMeasure_apply _ _ _ _ MeasurableSet.univ,
    rewardMeasure_of_law_eq_dirac (r := 0) (o₀ := Sum.inl 1) (by simp [twoStateExample])]
  simp

-- Both pairs at `x₂` are terminal.
example (ε : ℝ) : (twoStateExample ε).IsTerminal 1 0 ∧ (twoStateExample ε).IsTerminal 1 1 :=
  ⟨twoStateExample_isTerminal ε 0, twoStateExample_isTerminal ε 1⟩

/-- A one-state MDP whose only action ends the episode with reward `3`. -/
private noncomputable def endsWithThree : TerminalMDP Unit Unit where
  law _ _ := diracProba (3, Sum.inr ())

-- Its operator returns `δ₃` whatever the policy and the return-distribution function.
example (π : StochasticPolicy Unit Unit) (η : ReturnDistribution Unit Unit) :
    endsWithThree.bellmanOne π η () () = diracProba 3 := by
  have hr := rewardMeasure_of_law_eq_dirac (M := endsWithThree) (x := ()) (a := ())
    (r := 3) (o₀ := Sum.inr ()) rfl
  apply ProbabilityMeasure.toMeasure_injective
  change endsWithThree.rewardMeasure () () (Sum.inr ()) + _ = _
  simp [hr, diracProba]

-- The formula on Borel sets: the interval `[0, 5]` has mass `q([0, 5] × {†}) = 1`.
example (π : StochasticPolicy Unit Unit) (η : ReturnDistribution Unit Unit) :
    (endsWithThree.bellmanOne π η () () : Measure ℝ) (Set.Icc 0 5) = 1 := by
  rw [bellmanOne_apply _ _ _ _ _ measurableSet_Icc]
  have hr := rewardMeasure_of_law_eq_dirac (M := endsWithThree) (x := ()) (a := ())
    (r := 3) (o₀ := Sum.inr ()) rfl
  simp only [hr, reduceCtorEq, ite_false, lintegral_zero_measure, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp [endsWithThree, diracProba]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.DistributionalOptimalityNonContractionTests
