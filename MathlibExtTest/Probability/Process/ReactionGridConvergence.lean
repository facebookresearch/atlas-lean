/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionGridConvergence
import Mathlib.Tactic.NormNum

open Set Filter
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange.Test

open WantedExt.Biology.LocalCommonReactionPathWanted

-- A jump at 1/2, with distinct values on either side and the new value at the jump itself.
private noncomputable def halfStep : ReactionPath 1 :=
  ReactionGrid.fromSamples 1 (fun i ↦ integerVector 1 (fun _ ↦ if i.val = 0 then 0 else 1))

example : halfStep 0 0 = 0 ∧ halfStep (1 / 2) 0 = 1 := by
  norm_num [halfStep, ReactionGrid.fromSamples, ReactionGrid.index, ReactionGrid.cap, integerVector]

-- A mesh of thirds must not move that jump to 1/3 or past 2/3.
example : ReactionGrid.approximation 2 halfStep (1 / 2) 0 = 0 ∧
    ReactionGrid.approximation 2 halfStep (2 / 3) 0 = 1 := by
  have hfloor : ⌊(3 / 2 : ℝ≥0)⌋₊ = 1 := le_antisymm
    (Nat.le_of_lt_succ ((Nat.floor_lt zero_le).mpr (by norm_num)))
    ((Nat.le_floor_iff zero_le).mpr (NNReal.coe_le_coe.mp (by norm_num)))
  norm_num [ReactionGrid.approximation_apply, ReactionGrid.sample, ReactionGrid.grid, halfStep,
    ReactionGrid.fromSamples, ReactionGrid.index, ReactionGrid.cap, integerVector, hfloor]

example : Tendsto (fun n ↦ ReactionGrid.approximation n halfStep) atTop (𝓝 halfStep) := by
  apply J1Converges.tendsto
  apply j1Converges_grid_approximation
  intro t
  exact ⟨fun _ ↦ if (ReactionGrid.index 1 t).val = 0 then 0 else 1, rfl⟩

end ProbabilityTheory.ReactionTimeChange.Test
