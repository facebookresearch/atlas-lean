/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.LeontiefResources
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Leontief multi-resource allocation model

The cluster of 9 CPUs and 18 GB of memory with two agents, whose tasks need `⟨1 CPU, 4 GB⟩` and
`⟨3 CPUs, 1 GB⟩`: as fractions of the totals, `D 0 = ⟨1/9, 2/9⟩` and `D 1 = ⟨1/3, 1/18⟩`. The
normalized demands are `⟨1/2, 1⟩` and `⟨1, 1/6⟩`, memory is agent `0`'s dominant resource and
CPU agent `1`'s. The bundle `⟨1/3, 2/3⟩` has utility `2/3` for agent `0`, and in absolute units,
`⟨3 CPUs, 12 GB⟩`, it runs `(2/3) / (2/9) = 3` tasks of agent `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FairDivision.LeontiefResourcesTests

open MathlibExt.GameTheory.FairDivision.Leontief

/-- The cluster example: two agents, resources CPU (`0`) and memory (`1`). -/
noncomputable def clusterDemands : TaskDemands (Fin 2) (Fin 2) where
  demand := ![![1 / 9, 2 / 9], ![1 / 3, 1 / 18]]
  demand_nonneg i r := by fin_cases i <;> fin_cases r <;> norm_num
  demand_ne_zero i h := by
    have := congrFun h 1
    fin_cases i <;> norm_num at this

theorem clusterDemands_isDominant_zero : clusterDemands.IsDominant 0 1 := by
  intro r; fin_cases r <;> norm_num [clusterDemands]

theorem clusterDemands_isDominant_one : clusterDemands.IsDominant 1 0 := by
  intro r; fin_cases r <;> norm_num [clusterDemands]

/-- Agent `0`'s normalized demands are `⟨1/2, 1⟩`. -/
example : clusterDemands.normalized 0 0 = 1 / 2 ∧ clusterDemands.normalized 0 1 = 1 := by
  rw [clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_zero,
    clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_zero]
  norm_num [clusterDemands]

/-- Agent `1`'s normalized demands are `⟨1, 1/6⟩`. -/
example : clusterDemands.normalized 1 0 = 1 ∧ clusterDemands.normalized 1 1 = 1 / 6 := by
  rw [clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_one,
    clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_one]
  norm_num [clusterDemands]

/-- CPU is not a dominant resource of agent `0`. -/
example : ¬ clusterDemands.IsDominant 0 0 := by
  intro h
  have := h 1
  norm_num [clusterDemands] at this

/-- The bundle `⟨1/3, 2/3⟩ = (2/3) • d 0` has utility `2/3` for agent `0`. -/
theorem utility_bundle : clusterDemands.utility 0 ![1 / 3, 2 / 3] = 2 / 3 := by
  have h := (clusterDemands.utility_spec 0).2 (2 / 3) (by norm_num)
  have hb : (fun r => 2 / 3 * clusterDemands.normalized 0 r) = ![1 / 3, 2 / 3] := by
    funext r
    rw [clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_zero]
    fin_cases r <;> norm_num [clusterDemands]
  rwa [hb] at h

/-- With 9 CPUs and 18 GB, the bundle `⟨3 CPUs, 12 GB⟩` runs `3` tasks of agent `0`. -/
example :
    (clusterDemands.toAbsolute ![9, 18] (fun r => by fin_cases r <;> norm_num)).taskCount 0
      (fun r => ![9, 18] r * ![1 / 3, 2 / 3] r) = 3 := by
  rw [(clusterDemands.taskCount_eq_utility_div _ _ 0 _).1, utility_bundle,
    clusterDemands.maxDemand_eq_of_isDominant clusterDemands_isDominant_zero]
  norm_num [clusterDemands]

theorem clusterDemands_normalized_zero : clusterDemands.normalized 0 = ![1 / 2, 1] := by
  funext r
  rw [clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_zero]
  fin_cases r <;> norm_num [clusterDemands]

/-- On a bundle with nonnegative entries the utility is the largest level: the equal split
`⟨1/2, 1/2⟩` is worth `1/2` to agent `0`, whose memory demand binds. -/
example : clusterDemands.utility 0 ![1 / 2, 1 / 2] = 1 / 2 := by
  have hg := (clusterDemands.utility_spec 0).1 ![1 / 2, 1 / 2]
    (fun r => by fin_cases r <;> norm_num)
  rw [clusterDemands_normalized_zero] at hg
  refine le_antisymm ?_ (hg.2 ⟨by norm_num, fun r => ?_⟩)
  · have h1 := hg.1.2 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at h1
    exact h1
  · fin_cases r <;> norm_num

end MathlibExtTest.GameTheory.FairDivision.LeontiefResourcesTests
