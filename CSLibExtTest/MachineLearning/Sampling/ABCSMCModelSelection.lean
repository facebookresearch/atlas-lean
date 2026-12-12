/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.ABCSMCModelSelection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open ABCSMC
open scoped NNReal

noncomputable section

private def move : Perturbation (fun _ : Fin 2 ↦ Fin 2) (fun _ ↦ Fin 2) where
  weight m i := if m = 0 then (if i = 0 then 1 else 3) else (if i = 0 then 4 else 0)
  parameter _ i := i
  modelKernel k m :=
    let atZero : ℝ≥0 := if k = 0 then 1 / 3 else 3 / 4
    if m = 0 then atZero else 1 - atZero
  parameterKernel _ i θ := if θ = i then 1 / 4 else 3 / 4

private def prior (m : Fin 2) : ℝ≥0 := if m = 0 then 1 / 3 else 2 / 3

-- Destination model probability 13/24; its own parameter mixture has mass 5/8 at zero.
private theorem density_zero : move.density ⟨0, 0⟩ = 65 / 192 := by
  norm_num [Perturbation.density, Perturbation.modelMoveMass, modelPosterior, move,
    Fin.sum_univ_succ]

-- A genuinely mixed two-model transition still has mass one for arbitrary Markov parameter moves.
example (K : Fin 2 → ProbabilityTheory.Kernel (Fin 2) (Fin 2))
    [∀ m, ProbabilityTheory.IsMarkovKernel (K m)] :
    MeasureTheory.IsProbabilityMeasure (move.proposalMeasure K) := by
  apply move.isProbabilityMeasure_proposalMeasure K
  · norm_num [move, Fin.sum_univ_succ]
  · intro k
    by_cases h : k = 0 <;> norm_num [move, Fin.sum_univ_succ, h]
  · intro m
    by_cases h : m = 0 <;> norm_num [move, Fin.sum_univ_succ, h]

-- Two of three replicates meet the boundary exactly: (1/3)(1/2)(2/3)/(65/192).
example : move.weightUpdate prior (fun _ _ ↦ 1 / 2) id 1 ⟨0, 0⟩
    (fun i : Fin 3 ↦ if i = 2 then 2 else 1) = 64 / 195 := by
  simp only [Perturbation.weightUpdate, density_zero, acceptanceFraction, Fin.sum_univ_succ]
  norm_num [prior]

-- A single accepted first-population draw has unit weight. Multiple replicates need not.
example : acceptanceFraction id 1 (fun _ : Fin 1 ↦ 1) = 1 := by
  norm_num [acceptanceFraction, Fin.sum_univ_succ]

example : acceptanceFraction id 1 (fun i : Fin 2 ↦ if i = 0 then 2 else 1) = 1 / 2 := by
  simp only [acceptanceFraction, Fin.sum_univ_succ]
  norm_num

-- Conditioning on model zero retains its 1:3 parameter weights, not the model marginal.
example : parameterPosterior move.weight move.parameter 0 {1} = 3 / 4 := by
  norm_num [parameterPosterior, move, Fin.sum_univ_succ]
  simp [show (0 : Fin 1).succ = (1 : Fin 2) from rfl]

-- Equal posterior odds, unequal prior odds: this distinguishes the factor from raw odds.
example : bayesFactorEstimate move.weight prior 0 1 = some 2 := by
  norm_num [bayesFactorEstimate, modelPosterior, move, prior, Fin.sum_univ_succ]
  rfl

-- An extinct reference model yields no finite Bayes factor.
example : bayesFactorEstimate (fun m (_ : Fin 1) ↦ if m = 0 then 1 else 0) prior 0 1 = none := by
  norm_num [bayesFactorEstimate, modelPosterior, prior, Fin.sum_univ_succ]
  rfl

end
