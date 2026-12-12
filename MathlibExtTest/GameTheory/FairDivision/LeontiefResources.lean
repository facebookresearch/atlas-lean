/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.LeontiefResources
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the Leontief multi-resource allocation model

The cluster of 9 CPUs and 18 GB of memory with two agents, whose tasks need `⟨1 CPU, 4 GB⟩` and
`⟨3 CPUs, 1 GB⟩`: as fractions of the totals, `D 0 = ⟨1/9, 2/9⟩` and `D 1 = ⟨1/3, 1/18⟩`. The
normalized demands are `⟨1/2, 1⟩` and `⟨1, 1/6⟩`, memory is agent `0`'s dominant resource and
CPU agent `1`'s. The bundle `⟨1/3, 2/3⟩` has utility `2/3` for agent `0`, and in absolute units,
`⟨3 CPUs, 12 GB⟩`, it runs `(2/3) / (2/9) = 3` tasks of agent `0`; the bundle `⟨2/3, 1/9⟩` has
utility `2/3` for agent `1`, and `⟨6 CPUs, 2 GB⟩` runs `(2/3) / (1/3) = 2` tasks of agent `1`.

The mechanism properties are not vacuous: the equal split, which gives every agent `1/n` of
every resource whatever the reports, satisfies sharing incentive, envy-freeness,
strategyproofness and group strategyproofness, but it is not Pareto optimal, since in the
cluster example the allocation `⟨1/3, 2/3⟩`, `⟨2/3, 1/9⟩` gives both agents `2/3 > 1/2`.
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

/-- The bundle `⟨2/3, 1/9⟩ = (2/3) • d 1` has utility `2/3` for agent `1`. -/
theorem utility_bundle_one : clusterDemands.utility 1 ![2 / 3, 1 / 9] = 2 / 3 := by
  have h := (clusterDemands.utility_spec 1).2 (2 / 3) (by norm_num)
  have hb : (fun r => 2 / 3 * clusterDemands.normalized 1 r) = ![2 / 3, 1 / 9] := by
    funext r
    rw [clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_one]
    fin_cases r <;> norm_num [clusterDemands]
  rwa [hb] at h

/-- With 9 CPUs and 18 GB, the bundle `⟨6 CPUs, 2 GB⟩` runs `2` tasks of agent `1`. -/
example :
    (clusterDemands.toAbsolute ![9, 18] (fun r => by fin_cases r <;> norm_num)).taskCount 1
      (fun r => ![9, 18] r * ![2 / 3, 1 / 9] r) = 2 := by
  rw [(clusterDemands.taskCount_eq_utility_div _ _ 1 _).1, utility_bundle_one,
    clusterDemands.maxDemand_eq_of_isDominant clusterDemands_isDominant_one]
  norm_num [clusterDemands]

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

/-! ### The equal split -/

/-- The mechanism that gives every agent `1/n` of every resource, whatever the reports. -/
noncomputable def equalSplit {ι ρ : Type*} [Fintype ι] : AllocationMechanism ι ρ := fun _ =>
  { share := fun _ _ => 1 / (Fintype.card ι : ℝ)
    share_nonneg := fun _ _ => by positivity
    sum_share_le_one := fun _ => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
      · simp [h]
      · rw [mul_one_div_cancel (by exact_mod_cast h.ne')] }

theorem equalSplit_sharingIncentive {ι ρ : Type*} [Fintype ι] :
    (equalSplit : AllocationMechanism ι ρ).SharingIncentive := fun _ _ => le_rfl

theorem equalSplit_envyFree {ι ρ : Type*} [Fintype ι] :
    (equalSplit : AllocationMechanism ι ρ).EnvyFree := fun _ _ _ => le_rfl

theorem equalSplit_strategyproof {ι ρ : Type*} [Fintype ι] :
    (equalSplit : AllocationMechanism ι ρ).Strategyproof := fun _ _ _ _ => le_rfl

theorem equalSplit_groupStrategyproof {ι ρ : Type*} [Fintype ι] :
    (equalSplit : AllocationMechanism ι ρ).GroupStrategyproof := fun _ _ _ hC _ => by
  obtain ⟨i, hi⟩ := hC
  exact ⟨i, hi, le_rfl⟩

theorem clusterDemands_normalized_one : clusterDemands.normalized 1 = ![1, 1 / 6] := by
  funext r
  rw [clusterDemands.normalized_eq_of_isDominant clusterDemands_isDominant_one]
  fin_cases r <;> norm_num [clusterDemands]

/-- The allocation `⟨1/3, 2/3⟩`, `⟨2/3, 1/9⟩` of the cluster example. -/
noncomputable def clusterAllocation : ResourceAllocation (Fin 2) (Fin 2) where
  share := ![![1 / 3, 2 / 3], ![2 / 3, 1 / 9]]
  share_nonneg i r := by fin_cases i <;> fin_cases r <;> norm_num
  sum_share_le_one r := by fin_cases r <;> norm_num [Fin.sum_univ_two]

/-- The utility of agent `i` for the bundle `y • d i`, `y ≥ 0`, of the cluster example is `y`. -/
theorem utility_cluster_smul (i : Fin 2) {y : ℝ} (hy : 0 ≤ y) (a : Fin 2 → ℝ)
    (ha : a = fun r => y * clusterDemands.normalized i r) : clusterDemands.utility i a = y := by
  rw [ha]
  exact (clusterDemands.utility_spec i).2 y hy

/-- Agent `0` values the equal split at `1/2`. -/
theorem utility_equalSplit_zero :
    clusterDemands.utility 0 ((equalSplit clusterDemands).share 0) = 1 / 2 := by
  have hg := (clusterDemands.utility_spec 0).1 ((equalSplit clusterDemands).share 0)
    (fun r => by simp [equalSplit])
  rw [clusterDemands_normalized_zero] at hg
  refine le_antisymm ?_ (hg.2 ⟨by norm_num, fun r => ?_⟩)
  · simpa [equalSplit] using hg.1.2 1
  · fin_cases r <;> norm_num [equalSplit]

/-- Agent `1` values the equal split at `1/2`. -/
theorem utility_equalSplit_one :
    clusterDemands.utility 1 ((equalSplit clusterDemands).share 1) = 1 / 2 := by
  have hg := (clusterDemands.utility_spec 1).1 ((equalSplit clusterDemands).share 1)
    (fun r => by simp [equalSplit])
  rw [clusterDemands_normalized_one] at hg
  refine le_antisymm ?_ (hg.2 ⟨by norm_num, fun r => ?_⟩)
  · simpa [equalSplit] using hg.1.2 0
  · fin_cases r <;> norm_num [equalSplit]

/-- Both agents value their bundles in `clusterAllocation` at `2/3`. -/
theorem utility_clusterAllocation :
    clusterDemands.utility 0 (clusterAllocation.share 0) = 2 / 3 ∧
      clusterDemands.utility 1 (clusterAllocation.share 1) = 2 / 3 := by
  refine ⟨utility_cluster_smul 0 (by norm_num) _ (funext fun r => ?_),
    utility_cluster_smul 1 (by norm_num) _ (funext fun r => ?_)⟩
  · rw [clusterDemands_normalized_zero]; fin_cases r <;> norm_num [clusterAllocation]
  · rw [clusterDemands_normalized_one]; fin_cases r <;> norm_num [clusterAllocation]

/-- The equal split is not Pareto optimal. -/
example : ¬ (equalSplit : AllocationMechanism (Fin 2) (Fin 2)).ParetoOptimal := by
  intro h
  obtain ⟨j, hj⟩ := h clusterDemands clusterAllocation
    ⟨0, by rw [utility_equalSplit_zero, utility_clusterAllocation.1]; norm_num⟩
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · rw [utility_equalSplit_zero, utility_clusterAllocation.1] at hj; norm_num at hj
  · rw [utility_equalSplit_one, utility_clusterAllocation.2] at hj; norm_num at hj

end MathlibExtTest.GameTheory.FairDivision.LeontiefResourcesTests
