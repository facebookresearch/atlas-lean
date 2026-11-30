/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.MooreHodgson
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic

/-!
# Moore-Hodgson checks

Concrete consumers of `CSLibExt.Scheduling.SingleMachine.MooreHodgson`: a three-job instance
where the greedy set must drop the longest job, an instance where every job is feasible, and
an instance where no job is feasible. Each pins the greedy set cardinality through
`mooreHodgson_feasible` and `mooreHodgson_maximal` plus explicit feasible witnesses, then
reads the optimal tardy count off `mooreHodgson_optimal`. The drop-longest instance uses
processing times `3, 2, 2` with due dates `5, 5, 5`: any two jobs are feasible, all three are
not (total `7 > 5`), so the greedy set has two jobs and the optimum has one tardy job.
Elaboration checks, not results.
-/

namespace CSLibExtTest.Scheduling.SingleMachine.MooreHodgson

open Cslib.Scheduling.SingleMachine

/-- Processing times `3, 2, 2`: job `0` is the longest. -/
def p₁ : Fin 3 → ℤ := ![3, 2, 2]

/-- Due dates `5, 5, 5`: any two jobs are feasible, all three are not. -/
def d₁ : Fin 3 → ℤ := ![5, 5, 5]

theorem hp₁ : ∀ j, 0 ≤ p₁ j := by decide

theorem hd₁ : ∀ j, d₁ j = 5 := by decide

-- Jobs `1` and `2` are feasible together: `[1, 2]` completes them at `2` and `4`.
theorem s12_feasible : FeasibleSet p₁ d₁ ({1, 2} : Finset (Fin 3)) :=
  ⟨[1, 2], by decide, by decide, by decide⟩

-- All three jobs are infeasible: the last job of any schedule completes at `7 > 5`.
theorem no_three_feasible : ¬ FeasibleSet p₁ d₁ Finset.univ := by
  rintro ⟨σ, hnod, hmem, hwit⟩
  have h0mem : (0 : Fin 3) ∈ σ.toFinset :=
    List.mem_toFinset.mpr ((hmem 0).mpr (Finset.mem_univ 0))
  obtain ⟨l, -, hlmax⟩ := σ.toFinset.exists_max_image σ.idxOf ⟨0, h0mem⟩
  have htake : (σ.take (σ.idxOf l + 1)).toFinset = Finset.univ := by
    apply Finset.ext
    intro x
    constructor
    · intro _
      exact Finset.mem_univ x
    · intro _
      have hxσ : x ∈ σ := (hmem x).mpr (Finset.mem_univ x)
      have hlt : σ.idxOf x < σ.idxOf l + 1 :=
        Nat.lt_succ_of_le (hlmax x (List.mem_toFinset.mpr hxσ))
      exact List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt hxσ).2 hlt)
  have hC : completionTime p₁ σ l = ∑ i ∈ (σ.take (σ.idxOf l + 1)).toFinset, p₁ i :=
    (List.sum_toFinset p₁ (hnod.sublist (List.take_sublist _ _))).symm
  rw [htake] at hC
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), p₁ i = 7 := by decide
  rw [hsum] at hC
  have hle := hwit l (Finset.mem_univ l)
  rw [hC, hd₁ l] at hle
  omega

-- Every feasible set has at most two jobs: a three-job set is the infeasible full set.
theorem card_le_two_of_feasible : ∀ S, FeasibleSet p₁ d₁ S → S.card ≤ 2 := by
  intro S hS
  by_contra h
  have hlt : 2 < S.card := not_le.mp h
  have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hle : S.card ≤ 3 := by
    have h := Finset.card_le_univ S
    have hC : Fintype.card (Fin 3) = 3 := by decide
    omega
  have hSeq : S = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ S) (by omega)
  rw [hSeq] at hS
  exact absurd hS no_three_feasible

-- The greedy set has two jobs: `{1, 2}` is feasible and no three jobs are.
theorem mh_card_eq_two : (mooreHodgson p₁ d₁).card = 2 := by
  have h2 : (({1, 2} : Finset (Fin 3))).card = 2 := by decide
  have hlo := mooreHodgson_maximal p₁ d₁ hp₁ _ s12_feasible
  rw [h2] at hlo
  have hhi := card_le_two_of_feasible _ (mooreHodgson_feasible p₁ d₁ hp₁)
  omega

-- From maximality: every feasible set has at most two jobs.
example (S : Finset (Fin 3)) (hS : FeasibleSet p₁ d₁ S) : S.card ≤ 2 := by
  have h := mooreHodgson_maximal p₁ d₁ hp₁ S hS
  rw [mh_card_eq_two] at h
  exact h

-- From maximality: the full three-job set is infeasible.
example : ¬ FeasibleSet p₁ d₁ Finset.univ := by
  intro h
  have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hle := mooreHodgson_maximal p₁ d₁ hp₁ _ h
  rw [mh_card_eq_two, h3] at hle
  omega

-- The optimal schedule has one tardy job: `3 - 2 = 1`.
example : ∃ σ : List (Fin 3), IsSchedule σ ∧ numTardy p₁ d₁ σ = 1 := by
  obtain ⟨σ, hSched, -, hTardy, -⟩ := mooreHodgson_optimal p₁ d₁ hp₁
  refine ⟨σ, hSched, ?_⟩
  have hC : Fintype.card (Fin 3) = 3 := by decide
  have hT := hTardy
  rw [mh_card_eq_two, hC] at hT
  omega

/-- Processing times `1, 1, 1`. -/
def p₂ : Fin 3 → ℤ := ![1, 1, 1]

/-- Due dates `1, 2, 3`: every job fits. -/
def d₂ : Fin 3 → ℤ := ![1, 2, 3]

theorem hp₂ : ∀ j, 0 ≤ p₂ j := by decide

-- All three jobs are feasible: `[0, 1, 2]` completes them at `1`, `2` and `3`.
theorem all_feasible : FeasibleSet p₂ d₂ Finset.univ :=
  ⟨[0, 1, 2], by decide, by decide, by decide⟩

-- The greedy set keeps all three jobs.
theorem mh_card_eq_three : (mooreHodgson p₂ d₂).card = 3 := by
  have hmax := mooreHodgson_maximal p₂ d₂ hp₂ _ all_feasible
  have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  rw [h3] at hmax
  have hle : (mooreHodgson p₂ d₂).card ≤ 3 := by
    have h := Finset.card_le_univ (mooreHodgson p₂ d₂)
    have hC : Fintype.card (Fin 3) = 3 := by decide
    omega
  omega

-- The optimal schedule has no tardy job: `3 - 3 = 0`.
example : ∃ σ : List (Fin 3), IsSchedule σ ∧ numTardy p₂ d₂ σ = 0 := by
  obtain ⟨σ, hSched, -, hTardy, -⟩ := mooreHodgson_optimal p₂ d₂ hp₂
  refine ⟨σ, hSched, ?_⟩
  have hC : Fintype.card (Fin 3) = 3 := by decide
  have hT := hTardy
  rw [mh_card_eq_three, hC] at hT
  omega

/-- Processing times `2, 2`. -/
def p₃ : Fin 2 → ℤ := ![2, 2]

/-- Due dates `1, 1`: no job fits. -/
def d₃ : Fin 2 → ℤ := ![1, 1]

theorem hp₃ : ∀ j, 0 ≤ p₃ j := by decide

-- Every feasible set is empty: each job needs `2` units but is due at `1`.
theorem all_empty_of_feasible : ∀ S, FeasibleSet p₃ d₃ S → S.card = 0 := by
  intro S hS
  by_contra h
  have hpos : 0 < S.card := by omega
  obtain ⟨j, hjS⟩ := Finset.card_pos.mp hpos
  obtain ⟨σ, hnod, hmem, hwit⟩ := hS
  have hjσ : j ∈ σ := (hmem j).mpr hjS
  have hC : completionTime p₃ σ j = ∑ i ∈ (σ.take (σ.idxOf j + 1)).toFinset, p₃ i :=
    (List.sum_toFinset p₃ (hnod.sublist (List.take_sublist _ _))).symm
  have hjmem : j ∈ (σ.take (σ.idxOf j + 1)).toFinset :=
    List.mem_toFinset.mpr ((List.mem_take_iff_idxOf_lt hjσ).2 (Nat.lt_succ_self _))
  have hself : p₃ j ≤ completionTime p₃ σ j := by
    rw [hC]
    exact Finset.single_le_sum (fun i _ => hp₃ i) hjmem
  have hp2 : ∀ i, p₃ i = 2 := by decide
  have hd1 : ∀ i, d₃ i = 1 := by decide
  have h1 := hwit j hjS
  rw [hp2 j] at hself
  rw [hd1 j] at h1
  omega

-- The greedy set is empty.
theorem mh_card_eq_zero : (mooreHodgson p₃ d₃).card = 0 :=
  all_empty_of_feasible _ (mooreHodgson_feasible p₃ d₃ hp₃)

-- No singleton is feasible.
example (j : Fin 2) : ¬ FeasibleSet p₃ d₃ {j} := by
  intro h
  have h0 := all_empty_of_feasible {j} h
  simp at h0

-- The optimal schedule has two tardy jobs: `2 - 0 = 2`.
example : ∃ σ : List (Fin 2), IsSchedule σ ∧ numTardy p₃ d₃ σ = 2 := by
  obtain ⟨σ, hSched, -, hTardy, -⟩ := mooreHodgson_optimal p₃ d₃ hp₃
  refine ⟨σ, hSched, ?_⟩
  have hC : Fintype.card (Fin 2) = 2 := by decide
  have hT := hTardy
  rw [mh_card_eq_zero, hC] at hT
  omega

end CSLibExtTest.Scheduling.SingleMachine.MooreHodgson
