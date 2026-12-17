/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ParallelCorrectness

/-!
# Tests for parallel-correctness of conjunctive queries

* Sending every fact to a single worker makes every query parallel-correct.
* With no workers, the query with empty head and empty body is not parallel-correct: the
  characterization fails at the minimal assignment `id`, and the answer `[]` is lost directly.
* The join `Q(x, z) :- R(x, y), S(y, z)` is parallel-correct when both relations are hashed on the
  join variable `y`, and not when each fact is hashed on its first column: on the database
  `R(0, 1), S(1, 0)` the answer `[0, 0]` is found by no worker.
* Minimality matters: for `Q(x) :- R(x, y), R(x, z)` with each fact sent to the worker named by
  its second column, the assignment `x, y, z ↦ 0, 1, 2` needs facts held by two different workers,
  but it is not minimal, and the query is parallel-correct.
-/

@[expose] public section

namespace Cslib.Databases.ParallelCorrectnessTests

open Cslib.Databases.ConjunctiveQueries Cslib.Databases.ParallelCorrectness

/-- Every query is parallel-correct when one worker receives every fact. -/
example (Q : CQ) : ParallelCorrect Q (fun _ => Set.univ : Policy Unit) :=
  (parallelCorrect_iff_minimal_colocated Q _).2 fun _ _ => ⟨(), fun _ _ => trivial⟩

/-- The query `Q() :-`, with empty head and empty body. -/
def emptyQ : CQ := ⟨[], []⟩

/-- With no workers, `Q() :-` is not parallel-correct: `id` is minimal, as it needs no fact,
and no worker exists to receive its facts. -/
example (P : Policy Empty) : ¬ ParallelCorrect emptyQ P := by
  rw [parallelCorrect_iff_minimal_colocated]
  intro h
  obtain ⟨w, -⟩ := h id fun τ _ hτ => by simp [required, emptyQ] at hτ
  exact w.elim

/-- The same failure, read off the empty database: the centralized answer `[]` has no worker. -/
example (P : Policy Empty) : ¬ ParallelCorrectOn emptyQ P (fun _ => ∅) := by
  intro h
  have hmem : ([] : List ℕ) ∈ answers (fun _ => ∅) emptyQ :=
    ⟨id, fun a ha => by simp [emptyQ] at ha, rfl⟩
  rw [h] at hmem
  obtain ⟨w, -⟩ := Set.mem_iUnion.1 hmem
  exact w.elim

/-- `Q(x, z) :- R(x, y), S(y, z)` with `x, y, z = 0, 1, 2`, `R = 0` and `S = 1`. -/
def join : CQ := ⟨[0, 2], [(0, [0, 1]), (1, [1, 2])]⟩

/-- Hash both relations on the join variable `y` into two workers `0` and `1`: column `1` of an
`R`-fact, column `0` of an `S`-fact. -/
def hashY : Policy ℕ := fun f => if f.1 = 0 then {f.2.getD 1 0 % 2} else {f.2.getD 0 0 % 2}

/-- Hashing on the join variable is parallel-correct: the worker `σ y % 2` receives both facts
of every assignment `σ`. -/
example : ParallelCorrect join hashY := by
  rw [parallelCorrect_iff_minimal_colocated]
  intro σ _
  refine ⟨σ 1 % 2, fun f hf => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_required.1 hf
  simp only [join, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [hashY]

/-- Hash every fact on its first column into two workers `0` and `1`. -/
def hashFirst : Policy ℕ := fun f => {f.2.getD 0 0 % 2}

/-- The database `R(0, 1), S(1, 0)`. -/
def D₁ : DB := fun r => if r = 0 then {[0, 1]} else if r = 1 then {[1, 0]} else ∅

/-- Hashing on the first column is not parallel-correct for the join: `R(0, 1)` goes to worker
`0` and `S(1, 0)` to worker `1`, so the answer `[0, 0]` on `D₁` is found by no worker. -/
example : ¬ ParallelCorrectOn join hashFirst D₁ := by
  intro h
  have hmem : [0, 0] ∈ answers D₁ join :=
    ⟨fun v => if v = 1 then 1 else 0, by unfold Satisfies; decide, rfl⟩
  rw [h] at hmem
  obtain ⟨w, τ, hτ, -⟩ := Set.mem_iUnion.1 hmem
  have h₁ := mem_localDB.1 (hτ (0, [0, 1]) (by simp [join]))
  have h₂ := mem_localDB.1 (hτ (1, [1, 2]) (by simp [join]))
  simp [D₁, hashFirst] at h₁ h₂
  omega

/-- `Q(x) :- R(x, y), R(x, z)` with `x, y, z = 0, 1, 2`. -/
def twoEdges : CQ := ⟨[0], [(0, [0, 1]), (0, [0, 2])]⟩

/-- Send each fact to the worker named by its second column. -/
def bySecond : Policy ℕ := fun f => {f.2.getD 1 0}

/-- The assignment `x, y, z ↦ 0, 1, 2`. -/
def σ₀ : Assign := fun v => v

/-- `σ₀` needs `R(0, 1)`, held by worker `1` only, and `R(0, 2)`, held by worker `2` only. -/
example : ¬ ∃ w : ℕ, ∀ f ∈ required twoEdges σ₀, w ∈ bySecond f := by
  rintro ⟨w, hw⟩
  have h₁ := hw (0, [0, 1]) (by simp [required, twoEdges, σ₀])
  have h₂ := hw (0, [0, 2]) (by simp [required, twoEdges, σ₀])
  simp [bySecond] at h₁ h₂
  omega

/-- `σ₀` is not minimal: sending `z` to `1` keeps the head and needs only `R(0, 1)`. -/
example : ¬ IsMinimal twoEdges σ₀ := by
  intro h
  refine h (fun v => if v = 2 then 1 else v) rfl ?_
  rw [Finset.ssubset_iff_of_subset (by simp [required, twoEdges, σ₀])]
  exact ⟨(0, [0, 2]), by simp [required, twoEdges, σ₀], by simp [required, twoEdges]⟩

/-- A minimal assignment of `twoEdges` gives `y` and `z` the same value: otherwise sending `z` to
the value of `y` keeps the head and needs a proper subset of its facts. -/
theorem eq_of_isMinimal {σ : Assign} (h : IsMinimal twoEdges σ) : σ 2 = σ 1 := by
  by_contra hne
  refine h (fun v => if v = 2 then σ 1 else σ v) (by simp [twoEdges]) ?_
  rw [Finset.ssubset_iff_of_subset (by simp [required, twoEdges])]
  refine ⟨(0, [σ 0, σ 2]), by simp [required, twoEdges], ?_⟩
  simp [required, twoEdges, hne]

/-- Although `σ₀` has no single worker, `twoEdges` is parallel-correct for `bySecond`: every
minimal assignment `σ` needs only facts held by the worker `σ y`. -/
example : ParallelCorrect twoEdges bySecond := by
  rw [parallelCorrect_iff_minimal_colocated]
  intro σ hσ
  refine ⟨σ 1, fun f hf => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_required.1 hf
  simp only [twoEdges, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> simp [bySecond, eq_of_isMinimal hσ]

end Cslib.Databases.ParallelCorrectnessTests
