/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RockPaperScissors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the unique interior rest point of rock–paper–scissors -/

open Matrix
open Domains.Biology.Ecology.RockPaperScissors
open MathlibExt.Biology.Dynamics

-- With losses `a = (1, 2, 3)` and wins `b = (1, 1, 1)`, the matrix in Hofbauer and Sigmund's
-- convention `[[0, -a₂, b₃], [b₁, 0, -a₃], [-a₁, b₂, 0]]` is
-- `[[0, -2, 1], [1, 0, -3], [-1, 1, 0]]`.
example : rpsMatrix ![1, 2, 3] ![1, 1, 1] = !![0, -2, 1; 1, 0, -3; -1, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpsMatrix]

-- For these losses and wins, `(1/2, 1/4, 1/4)` is an interior rest point: every payoff is `-1/4`.
private lemma rpsTest_interior : InInterior ![1 / 2, 1 / 4, 1 / 4] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

private lemma rpsTest_restPoint :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y)
      ![1 / 2, 1 / 4, 1 / 4] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

-- By `existsUnique_interiorRestPoint` it is the only one.
example (z : Fin 3 → ℝ) (hz : InInterior z)
    (hrest : Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y) z) :
    z = ![1 / 2, 1 / 4, 1 / 4] :=
  (existsUnique_interiorRestPoint ![1, 2, 3] ![1, 1, 1]
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)).unique
    ⟨hz, hrest⟩ ⟨rpsTest_interior, rpsTest_restPoint⟩

-- The rest-point weights are `n = (6 + 3 + 1, 3 + 1 + 1, 2 + 2 + 1) = (10, 5, 5)`, and
-- `det A = 1 - 6 = -5`.
example : restWeight ![1, 2, 3] ![1, 1, 1] = ![10, 5, 5] := by
  ext i
  fin_cases i <;> norm_num [restWeight]

example : (rpsMatrix ![1, 2, 3] ![1, 1, 1]).det = -5 := by
  rw [det_rpsMatrix]
  norm_num

-- By `payoff_of_isRestPoint`, `z = n / 20` and every payoff and `zᵀ A z` equal `-5 / 20 = -1/4`.
example : (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) =
      (fun i => restWeight ![1, 2, 3] ![1, 1, 1] i / ∑ j, restWeight ![1, 2, 3] ![1, 1, 1] j) ∧
    (∀ i, (rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ ![1 / 2, 1 / 4, 1 / 4]) i = -1 / 4) ∧
    ![1 / 2, 1 / 4, 1 / 4] ⬝ᵥ (rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ ![1 / 2, 1 / 4, 1 / 4]) =
      -1 / 4 := by
  obtain ⟨h1, h2, h3⟩ := payoff_of_isRestPoint (a := ![1, 2, 3]) (b := ![1, 1, 1])
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    rpsTest_interior rpsTest_restPoint
  have hn : ∑ j, restWeight ![1, 2, 3] ![1, 1, 1] j = 20 := by
    norm_num [restWeight, Fin.sum_univ_three]
  refine ⟨h1, fun i => ?_, ?_⟩
  · rw [h2 i, hn]
    norm_num
  · rw [h3, hn]
    norm_num

-- The barycenter is in the interior but is no rest point of this game: its payoffs
-- `-1/3, -2/3, 0` differ.
example : ¬ Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y)
    ![1 / 3, 1 / 3, 1 / 3] := by
  intro h
  have h1 := h 1
  norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three] at h1

-- The vertex `e₁` is a rest point, on the boundary of `S₃`, not in its interior.
example : Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y) ![1, 0, 0] ∧
    ¬ InInterior ![1, 0, 0] := by
  refine ⟨fun i => ?_, fun h => ?_⟩
  · fin_cases i <;>
      norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  · have h1 := h.1 1
    norm_num at h1
