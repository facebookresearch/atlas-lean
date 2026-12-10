/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Decision.StochasticDecisionValues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for finite-scenario decision values

Unequal scenario weights separate the two gaps, a zero-weight scenario gives equality for both,
and an infeasible action checks that the extrema are taken over the same feasible set throughout.
-/

open MathlibExt.Probability.Decision.ValueOfInformation
open MathlibExt.Probability.FiniteProbability (expectation_eq_dotProduct)

noncomputable section

private def actions : Finset (Fin 3) := {0, 1}

private theorem hActions : actions.Nonempty := Finset.insert_nonempty _ _

private def scenario (i : Fin 2) (_ : Fin 1) : ℝ := if i = 0 then -1 else 1

private def weights (i : Fin 2) : ℝ := if i = 0 then 1 / 4 else 3 / 4

private def objective (a : Fin 3) (z : Fin 1 → ℝ) : ℝ :=
  if a = 0 then (if z 0 = -1 then -1 else if z 0 = 1 then 5 else -4)
  else if a = 1 then (if z 0 = -1 then 7 else if z 0 = 1 then 2 else 6)
  else 100 * z 0

private theorem mean_eq : (∑ i : Fin 2, weights i • scenario i) = fun _ ↦ (1 / 2 : ℝ) := by
  funext j
  norm_num [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weights, scenario]

-- At the mean, the costs are (-4, 6), so 0 minimizes the cost and 1 maximizes it.
private theorem mean_optima (y : Fin 3) (hy : y ∈ actions) :
    let m := ∑ i : Fin 2, weights i • scenario i
    objective 0 m ≤ objective y m ∧ objective y m ≤ objective 1 m := by
  dsimp only
  rw [mean_eq]
  simp only [actions, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> norm_num [objective]

-- The feasible costs in the two scenarios are (-1, 7) and (5, 2).
-- Both perfect-information gaps are 2, but both stochastic-solution gaps are 1/4.
example :
    let J := fun a ↦ ∑ i : Fin 2, weights i * objective a (scenario i)
    let wsMin := ∑ i : Fin 2, weights i * actions.inf' hActions (fun a ↦ objective a (scenario i))
    let wsMax := ∑ i : Fin 2, weights i * actions.sup' hActions (fun a ↦ objective a (scenario i))
    let hnMin := actions.inf' hActions J
    let hnMax := actions.sup' hActions J
    wsMin = 5 / 4 ∧ hnMin = 13 / 4 ∧ J 0 = 7 / 2 ∧ J 1 = 13 / 4 ∧
      hnMax = 7 / 2 ∧ wsMax = 11 / 2 ∧
      hnMin - wsMin = 2 ∧ wsMax - hnMax = 2 ∧ J 0 - hnMin = 1 / 4 ∧ hnMax - J 1 = 1 / 4 := by
  norm_num [actions, weights, scenario, objective, Fin.sum_univ_two,
    Finset.inf'_insert (Finset.singleton_nonempty (1 : Fin 3)),
    Finset.sup'_insert (Finset.singleton_nonempty (1 : Fin 3)), min_def, max_def]

-- With probability one on scenario 0 the mean is that scenario, so evaluating either
-- mean-scenario optimum yields exactly the corresponding here-and-now and wait-and-see value.
example :
    let p := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
    let J := fun a ↦ ∑ i : Fin 2, p i * objective a (scenario i)
    let wsMin := ∑ i : Fin 2, p i * actions.inf' hActions (fun a ↦ objective a (scenario i))
    let wsMax := ∑ i : Fin 2, p i * actions.sup' hActions (fun a ↦ objective a (scenario i))
    let hnMin := actions.inf' hActions J
    let hnMax := actions.sup' hActions J
    (∑ i : Fin 2, p i • scenario i) = scenario 0 ∧
      wsMin = -1 ∧ hnMin = J 0 ∧ wsMax = 7 ∧ hnMax = J 1 ∧
      hnMin - wsMin = 0 ∧ wsMax - hnMax = 0 ∧ J 0 - hnMin = 0 ∧ hnMax - J 1 = 0 := by
  refine ⟨?_, ?_⟩
  · funext j
    norm_num [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scenario]
  · norm_num [actions, scenario, objective, Fin.sum_univ_two,
      Finset.inf'_insert (Finset.singleton_nonempty (1 : Fin 3)),
      Finset.sup'_insert (Finset.singleton_nonempty (1 : Fin 3)), min_def, max_def]

private theorem weights_nonneg (i : Fin 2) : 0 ≤ weights i := by
  unfold weights
  split <;> norm_num

private theorem weights_sum : ∑ i : Fin 2, weights i = 1 := by
  norm_num [Fin.sum_univ_two, weights]

-- Client: check both wait-and-see comparisons and both EVPI clauses against explicit sums.
-- Do not use the theorem's local aliases for WS and HN to specify the expected result.
example :
    let J := fun a ↦ ∑ i : Fin 2, weights i * objective a (scenario i)
    let wsMin := ∑ i : Fin 2, weights i * actions.inf' hActions (fun a ↦ objective a (scenario i))
    let wsMax := ∑ i : Fin 2, weights i * actions.sup' hActions (fun a ↦ objective a (scenario i))
    let hnMin := actions.inf' hActions J
    let hnMax := actions.sup' hActions J
    wsMin ≤ hnMin ∧ hnMax ≤ wsMax ∧ 0 ≤ hnMin - wsMin ∧ 0 ≤ wsMax - hnMax := by
  have h := wait_and_see_here_and_now actions hActions scenario weights
    weights_nonneg weights_sum objective
  simp only [expectation_eq_dotProduct, dotProduct] at h
  exact ⟨h.1.1, h.2.1, h.1.2.2.1, h.2.2.2.1⟩

-- Client: apply the public theorem to the mean-scenario minimizer and maximizer.
example :
    let J := fun a ↦ ∑ i : Fin 2, weights i * objective a (scenario i)
    0 ≤ J 0 - actions.inf' hActions J ∧ 0 ≤ actions.sup' hActions J - J 1 := by
  obtain ⟨⟨_, _, _, hMin⟩, ⟨_, _, _, hMax⟩⟩ :=
    wait_and_see_here_and_now actions hActions scenario weights weights_nonneg weights_sum objective
  have hMin' := hMin 0 (by simp [actions]) (fun y hy ↦ (mean_optima y hy).1)
  have hMax' := hMax 1 (by simp [actions]) (fun y hy ↦ (mean_optima y hy).2)
  simpa only [expectation_eq_dotProduct, dotProduct] using And.intro hMin' hMax'
