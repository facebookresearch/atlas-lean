/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.OneBlock
public import Mathlib.Data.Finset.Sort

/-!
# Boundary states for the consecutive-ones property

A row is its set of original column IDs. At a boundary with remaining columns `T`, a
row has started if some of its columns have already been used. If some of its columns
also remain, the next chosen column must belong to it. The history of the order inside
the prefix is otherwise irrelevant **if its choices obeyed the boundary rule at every step**.
The remaining set alone cannot certify an arbitrary supplied prefix. For a row marking 0 and 2,
`[0,1]` and `[1,0]` both leave `{2}`; appending 2 fails after the first but works after the second.
-/

@[expose] public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset List.OneBlock
variable {n : ℕ}

/-- **A row has a marked column outside the remaining set.**

Source: subset boundary condition for a contiguous interval of ones. -/
def Started (T R : Finset (Fin n)) := ∃ z ∈ R, z ∉ T

/-- **Row test for a proposed next column.** Every row that has started and still has a one
remaining must contain the proposed column. Membership of the column in `T` is a separate
condition in `valid_cons`; this predicate alone does not ensure the column is unused.

Source: common contiguous-subset constraint; compare Wikipedia, *PQ tree*, introduction,
https://en.wikipedia.org/wiki/PQ_tree (model only). The boundary recurrence is proved here. -/
def Allows (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) :=
  ∀ R ∈ rows, Started T R → (∃ y ∈ T, y ∈ R) → x ∈ R

instance (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) :
    Decidable (Allows rows T x) := by unfold Allows Started; infer_instance

/-- **Suffix orders from a boundary.** A list uses precisely the remaining columns,
each once, and obeys the one-block residual condition for every supplied row.

Source: list interval characterization with the set of already-used columns. -/
def Valid (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (l : List (Fin n)) :=
  l.Nodup ∧ l.toFinset = T ∧ ∀ R ∈ rows, Residual (Started T R) (· ∈ R) l

private theorem started_erase {T R : Finset (Fin n)} {x : Fin n} :
    Started (T.erase x) R ↔ Started T R ∨ x ∈ R := by
  simp only [Started,mem_erase]; grind

/-- **The admissibility test gives an exact one-column step.** Forcing a marked column
in each unfinished row loses no globally valid ordering. Conversely any valid suffix
after an allowed step extends to a valid suffix before it.

Source: `List.OneBlock.step` applied simultaneously to all rows. -/
theorem valid_cons (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) (l) :
    Valid rows T (x::l) ↔ x ∈ T ∧ Allows rows T x ∧ Valid rows (T.erase x) l := by
  constructor
  · rintro ⟨nd,eq,good⟩; obtain ⟨fresh,sub⟩ := List.nodup_cons.mp nd
    have ins : insert x l.toFinset = T := by simpa using eq
    have mx : x ∈ T := ins ▸ mem_insert_self ..
    have small : l.toFinset = T.erase x := by rw [← ins,erase_insert (by simpa using fresh)]
    refine ⟨mx,?_,sub,small,?_⟩
    · intro R mr past future; apply ((step ..).mp (good R mr)).1 past
      obtain ⟨y,my,hit⟩ := future; exact ⟨y,List.mem_toFinset.mp (eq.symm ▸ my),hit⟩
    · intro R mr; rw [started_erase]; exact ((step ..).mp (good R mr)).2
  · rintro ⟨mx,allow,nd,small,good⟩
    have fresh : x ∉ l := by intro m; exact notMem_erase x T (small ▸ List.mem_toFinset.mpr m)
    have eq : (x::l).toFinset = T := by simp [small,insert_erase mx]
    refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,eq,?_⟩; intro R mr; apply (step ..).mpr
    refine ⟨?_,?_⟩
    · rintro past ⟨y,m,hit⟩; exact allow R mr past ⟨y,eq ▸ List.mem_toFinset.mpr m,hit⟩
    · have h := good R mr; rwa [started_erase] at h

/-- **Only the empty list is valid when nothing remains.** This includes matrices
with no columns and matrices with vacuous rows.

Source: residual order definition at the terminal subset. -/
theorem valid_empty (rows : List (Finset (Fin n))) (l) : Valid rows ∅ l ↔ l = [] := by
  constructor
  · intro ok; simpa using ok.2.1
  · rintro rfl; simp [Valid,Residual,Initial,Block]

/-- **At the initial boundary validity is exactly the full permutation and positional
interval property.** The same order is tested against every row, preserving original
column identities even when two columns have identical entries.

Source: `List.OneBlock.block_iff` and the empty initial prefix. -/
theorem valid_univ (rows : List (Finset (Fin n))) (l) : Valid rows univ l ↔
    l.Nodup ∧ l.toFinset = univ ∧ ∀ R ∈ rows, ∀ i j k : Fin l.length, i ≤ j → j ≤ k →
      l.get i ∈ R → l.get k ∈ R → l.get j ∈ R := by simp [Valid,Residual,Started,block_iff]

end Cslib.Algorithms.Lean.ConsecutiveOnes
