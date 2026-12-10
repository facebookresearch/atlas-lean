/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.DominantResourceFairness
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the dominant resource fairness mechanism

* Positive demands, one round: the cluster of 9 CPUs and 18 GB with normalized demands
  `⟨1/2, 1⟩` and `⟨1, 1/6⟩` gets `x = 1 / max (3/2, 7/6) = 2/3`, so agent `0` receives
  `⟨1/3, 2/3⟩` and agent `1` receives `⟨2/3, 1/9⟩`; with normalized demands `⟨1, 1/2⟩`,
  `⟨1/2, 1⟩` and `⟨1/2, 1⟩` every agent gets `1 / (2 + 1/2) = 2/5`.
* Zero demands, two rounds: with normalized demands `⟨1, 0⟩`, `⟨0, 1⟩` and `⟨0, 1⟩`, the first
  round raises every dominant share to `1/2` and saturates resource `1`, freezing agents `1` and
  `2`; the second gives agent `0` the other half of resource `0`. Agent `0` ends with all of
  resource `0` and agents `1` and `2` with half of resource `1` each.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExtTest.GameTheory.FairDivision.DominantResourceFairnessTests

open Finset MathlibExt.GameTheory.FairDivision.Leontief

/-! ### Positive demands -/

/-- The cluster example, given by its normalized demands. -/
noncomputable def cluster : TaskDemands (Fin 2) (Fin 2) where
  demand := ![![1 / 2, 1], ![1, 1 / 6]]
  demand_nonneg i r := by fin_cases i <;> fin_cases r <;> norm_num
  demand_ne_zero i h := by
    have h0 := congrFun h 0
    fin_cases i <;> norm_num at h0

theorem cluster_normalized (i r : Fin 2) : cluster.normalized i r = cluster.demand i r := by
  fin_cases i
  · rw [cluster.normalized_eq_of_isDominant (r₀ := 1) (fun r' => by
      fin_cases r' <;> norm_num [cluster])]
    norm_num [cluster]
  · rw [cluster.normalized_eq_of_isDominant (r₀ := 0) (fun r' => by
      fin_cases r' <;> norm_num [cluster])]
    norm_num [cluster]

theorem cluster_sup : (⨆ r, ∑ i, cluster.normalized i r) = 3 / 2 := by
  have h : ∀ r, ∑ i, cluster.normalized i r = ![3 / 2, 7 / 6] r := fun r => by
    simp only [cluster_normalized, Fin.sum_univ_two]
    fin_cases r <;> norm_num [cluster]
  simp only [h]
  refine le_antisymm (ciSup_le fun r => ?_) ?_
  · fin_cases r <;> norm_num
  · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by norm_num)

/-- DRF gives agent `0` the fractions `⟨1/3, 2/3⟩` and agent `1` the fractions `⟨2/3, 1/9⟩`, and
both dominant shares are `2/3`. -/
example : (drf cluster).share 0 = ![1 / 3, 2 / 3] ∧ (drf cluster).share 1 = ![2 / 3, 1 / 9] ∧
    ∀ i, cluster.utility i ((drf cluster).share i) = 2 / 3 := by
  have hpos : ∀ i r, 0 < cluster.normalized i r := fun i r => by
    rw [cluster_normalized]; fin_cases i <;> fin_cases r <;> norm_num [cluster]
  obtain ⟨-, hshare, hutil⟩ := drf_of_forall_pos cluster hpos
  rw [cluster_sup] at hshare hutil
  refine ⟨funext fun r => ?_, funext fun r => ?_, fun i => by rw [hutil]; norm_num⟩ <;>
    · rw [hshare, cluster_normalized]
      fin_cases r <;> norm_num [cluster]

/-- Normalized demands `⟨1, 1/2⟩`, `⟨1/2, 1⟩` and `⟨1/2, 1⟩`. -/
noncomputable def nearZero : TaskDemands (Fin 3) (Fin 2) where
  demand := ![![1, 1 / 2], ![1 / 2, 1], ![1 / 2, 1]]
  demand_nonneg i r := by fin_cases i <;> fin_cases r <;> norm_num
  demand_ne_zero i h := by
    have h0 := congrFun h 0
    fin_cases i <;> norm_num at h0

theorem nearZero_normalized (i : Fin 3) (r : Fin 2) :
    nearZero.normalized i r = nearZero.demand i r := by
  fin_cases i
  · rw [nearZero.normalized_eq_of_isDominant (r₀ := 0) (fun r' => by
      fin_cases r' <;> norm_num [nearZero])]
    norm_num [nearZero]
  all_goals
    rw [nearZero.normalized_eq_of_isDominant (r₀ := 1) (fun r' => by
      fin_cases r' <;> norm_num [nearZero])]
    norm_num [nearZero]

/-- With positive demands `⟨1, 1/2⟩`, `⟨1/2, 1⟩`, `⟨1/2, 1⟩` every dominant share is `2/5`, and
agent `0` receives only `2/5` of resource `0`. -/
example : (∀ i, nearZero.utility i ((drf nearZero).share i) = 2 / 5) ∧
    (drf nearZero).share 0 0 = 2 / 5 := by
  have hpos : ∀ i r, 0 < nearZero.normalized i r := fun i r => by
    rw [nearZero_normalized]; fin_cases i <;> fin_cases r <;> norm_num [nearZero]
  have hsup : (⨆ r, ∑ i, nearZero.normalized i r) = 5 / 2 := by
    have h : ∀ r, ∑ i, nearZero.normalized i r = ![2, 5 / 2] r := fun r => by
      simp only [nearZero_normalized, Fin.sum_univ_three]
      fin_cases r <;> norm_num [nearZero]
    simp only [h]
    refine le_antisymm (ciSup_le fun r => ?_) ?_
    · fin_cases r <;> norm_num
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by norm_num)
  obtain ⟨-, hshare, hutil⟩ := drf_of_forall_pos nearZero hpos
  rw [hsup] at hshare hutil
  refine ⟨fun i => by rw [hutil]; norm_num, ?_⟩
  rw [hshare, nearZero_normalized]
  norm_num [nearZero]

/-! ### Zero demands -/

/-- Normalized demands `⟨1, 0⟩`, `⟨0, 1⟩` and `⟨0, 1⟩`. -/
noncomputable def zeroDemands : TaskDemands (Fin 3) (Fin 2) where
  demand := ![![1, 0], ![0, 1], ![0, 1]]
  demand_nonneg i r := by fin_cases i <;> fin_cases r <;> norm_num
  demand_ne_zero i h := by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp at h0 h1

theorem zeroDemands_normalized (i : Fin 3) (r : Fin 2) :
    zeroDemands.normalized i r = ![![1, 0], ![0, 1], ![0, 1]] i r := by
  fin_cases i
  · rw [zeroDemands.normalized_eq_of_isDominant (r₀ := 0) (fun r' => by
      fin_cases r' <;> norm_num [zeroDemands])]
    fin_cases r <;> norm_num [zeroDemands]
  all_goals
    rw [zeroDemands.normalized_eq_of_isDominant (r₀ := 1) (fun r' => by
      fin_cases r' <;> norm_num [zeroDemands])]
    fin_cases r <;> norm_num [zeroDemands]

/-- The state before round 1. -/
noncomputable def σ₀ : DRF.State (Fin 3) (Fin 2) := ⟨univ, fun _ => 1⟩

/-- The state before round 2. -/
noncomputable def σ₁ : DRF.State (Fin 3) (Fin 2) := ⟨{0}, ![1 / 2, 0]⟩

theorem load_σ₀ : DRF.load zeroDemands σ₀ = ![1, 2] := by
  funext r
  simp only [DRF.load, σ₀, zeroDemands_normalized, Fin.sum_univ_three]
  fin_cases r <;> norm_num

theorem increment_σ₀ : DRF.increment zeroDemands σ₀ = 1 / 2 := by
  have hdem : DRF.demanded zeroDemands σ₀ = univ := by
    ext r
    simp only [mem_univ, iff_true, DRF.mem_demanded, load_σ₀]
    fin_cases r <;> norm_num
  have hne : (DRF.demanded zeroDemands σ₀).Nonempty := by rw [hdem]; exact univ_nonempty
  rw [DRF.increment, dite_eq_left hne]
  apply le_antisymm
  · refine (inf'_le _ (hdem ▸ mem_univ (1 : Fin 2))).trans_eq ?_
    rw [load_σ₀]
    norm_num [σ₀]
  · refine le_inf' hne _ fun r _ => ?_
    rw [load_σ₀]
    fin_cases r <;> norm_num [σ₀]

theorem step_σ₀ : DRF.step zeroDemands σ₀ = σ₁ := by
  have hs : (fun r => σ₀.surplus r - DRF.increment zeroDemands σ₀ * DRF.load zeroDemands σ₀ r) =
      ![1 / 2, 0] := by
    funext r
    rw [increment_σ₀, load_σ₀]
    fin_cases r <;> norm_num [σ₀]
  have hs' : ∀ r, σ₀.surplus r - DRF.increment zeroDemands σ₀ * DRF.load zeroDemands σ₀ r =
      ![1 / 2, 0] r := fun r => congrFun hs r
  simp only [DRF.step, σ₁, DRF.State.mk.injEq]
  refine ⟨?_, hs⟩
  ext i
  simp only [mem_filter, mem_singleton, hs']
  fin_cases i
  · refine ⟨fun _ => rfl, fun _ => ⟨mem_univ _, fun r hr => ?_⟩⟩
    rw [zeroDemands_normalized] at hr
    fin_cases r
    · norm_num
    · norm_num at hr
  all_goals
    refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have := h.2 1 (by rw [zeroDemands_normalized]; norm_num)
    norm_num at this

theorem load_σ₁ : DRF.load zeroDemands σ₁ = ![1, 0] := by
  funext r
  simp only [DRF.load, σ₁, sum_singleton, zeroDemands_normalized]
  fin_cases r <;> norm_num

theorem increment_σ₁ : DRF.increment zeroDemands σ₁ = 1 / 2 := by
  have hdem : DRF.demanded zeroDemands σ₁ = {0} := by
    ext r
    simp only [DRF.mem_demanded, load_σ₁, mem_singleton]
    fin_cases r <;> norm_num
  have hne : (DRF.demanded zeroDemands σ₁).Nonempty := by rw [hdem]; exact singleton_nonempty 0
  rw [DRF.increment, dite_eq_left hne]
  have : (DRF.demanded zeroDemands σ₁).inf' hne
      (fun r => σ₁.surplus r / DRF.load zeroDemands σ₁ r) =
      ({0} : Finset (Fin 2)).inf' (singleton_nonempty 0)
        (fun r => σ₁.surplus r / DRF.load zeroDemands σ₁ r) := by
    congr 1
  rw [this, inf'_singleton, load_σ₁]
  norm_num [σ₁]

theorem step_σ₁_active : (DRF.step zeroDemands σ₁).active = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  simp only [DRF.step, mem_filter] at hi
  obtain ⟨hi₁, h⟩ := hi
  have hi0 : i = 0 := by simpa [σ₁] using hi₁
  subst hi0
  have := h 0 (by rw [zeroDemands_normalized]; norm_num)
  rw [increment_σ₁, load_σ₁] at this
  norm_num [σ₁] at this

theorem state_one : DRF.state zeroDemands 1 = σ₁ := step_σ₀

theorem state_two_active : (DRF.state zeroDemands 2).active = ∅ := by
  change (DRF.step zeroDemands (DRF.state zeroDemands 1)).active = ∅
  rw [state_one]
  exact step_σ₁_active

/-- In the zero-demand example, DRF gives agent `0` all of resource `0` and agents `1` and `2`
half of resource `1` each: dominant shares `1`, `1/2` and `1/2`. -/
example : (drf zeroDemands).share 0 = ![1, 0] ∧ (drf zeroDemands).share 1 = ![0, 1 / 2] ∧
    (drf zeroDemands).share 2 = ![0, 1 / 2] := by
  have h2 : ∀ i r, DRF.roundShare zeroDemands 2 i r = 0 := fun i r => by
    simp [DRF.roundShare, state_two_active]
  have h0 : ∀ i r, DRF.roundShare zeroDemands 0 i r =
      1 / 2 * ![![1, 0], ![0, 1], ![0, 1]] i r := fun i r => by
    have hmem : i ∈ (DRF.state zeroDemands 0).active := mem_univ i
    rw [DRF.roundShare, ite_eq_left hmem, zeroDemands_normalized]
    rw [show DRF.state zeroDemands 0 = σ₀ from rfl, increment_σ₀]
  have h1 : ∀ i r, DRF.roundShare zeroDemands 1 i r =
      if i = 0 then 1 / 2 * ![![1, 0], ![0, 1], ![0, 1]] i r else 0 := fun i r => by
    rw [DRF.roundShare, state_one, increment_σ₁, zeroDemands_normalized]
    simp [σ₁]
  have hshare : ∀ i r, (drf zeroDemands).share i r =
      DRF.roundShare zeroDemands 0 i r + DRF.roundShare zeroDemands 1 i r := fun i r => by
    change DRF.share zeroDemands i r = _
    simp only [DRF.share, Fintype.card_fin, sum_range_succ, range_zero, sum_empty, h2]
    ring
  refine ⟨funext fun r => ?_, funext fun r => ?_, funext fun r => ?_⟩ <;>
    · rw [hshare, h0, h1]
      fin_cases r <;> norm_num

end MathlibExtTest.GameTheory.FairDivision.DominantResourceFairnessTests
