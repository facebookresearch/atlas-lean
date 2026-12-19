/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Simultaneous tape updates implemented in place -/

@[expose] public section
namespace SnapshotOrder
open Finset

/-- **Each clock writes its scheduled cells, reading saved inputs or the current tape.**
A row's function sees exactly its declared neighbor values. With injective clocks this
is a serial execution. The initial cells in the backup set remain available separately.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, reads and writes at tape positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape reads and writes. The snapshot scheduling semantics is local. Defined here. -/
def state {I : Type*} [DecidableEq I] (read : I → Finset I) (rank : I → Nat) (B : Finset I)
    (f : (i : I) → (read i → Bool) → Bool) (x : I → Bool) : Nat → I → Bool
  | 0 => x
  | k+1 => fun i => if rank i=k then f i (fun j => if j.val ∈ B then x j else
      state read rank B f x k j) else state read rank B f x k i

/-- **A sufficient backup set preserves simultaneous results for all local functions.**
Observe every cell immediately after its sole scheduled write. Self-dependencies
read the old value at the same clock and need no special convention.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, reads and writes at tape positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape cells. The universal correctness property is local. Defined here. -/
def Sufficient {I : Type*} [DecidableEq I] (read : I → Finset I) (rank : I → Nat) (B : Finset I) :=
  ∀ f x i,state read rank B f x (rank i+1) i=f i (fun j => x j)

/-- **A source needs a backup precisely if a consumer reads it strictly after its write.**
The sources of inverted dependencies form the unique least correct backup set for a
fixed schedule. Over all serial schedules, a backup set works exactly when the
remaining read-before-write constraints on distinct cells have a strict natural ranking.
Any such ranks can be refined to distinct clocks without sacrificing an inequality.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, reads and writes at tape positions, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed reads and writes. The universal backup criterion is local. Proved here. -/
theorem backups {I : Type*} [Finite I] [DecidableEq I] (read : I → Finset I) (B : Finset I) :
    let late := fun (r : I → Nat) => {j : I | ∃ i,j ∈ read i ∧ r j < r i}
    (∀ r,Sufficient read r B ↔ late r ⊆ (B : Set I)) ∧
      ((∃ r,Function.Injective r ∧ Sufficient read r B) ↔ ∃ t : I → Nat,
        ∀ i j,j ∈ read i → j≠i → j ∉ B → t i < t j) := by
  classical
  let _ := Fintype.ofFinite I
  intro late
  have prior (r : I → Nat) f x k j (le : k ≤ r j) : state read r B f x k j=x j := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [state,ite_eq_right (show r j≠k by omega)] using ih (by omega)
  have after (r : I → Nat) f x k j (lt : r j < k) :
      state read r B f x k j=state read r B f x (r j+1) j := by
    induction k with | zero => omega | succ k ih =>
      by_cases eq : r j=k
      · rw [eq]
      · simpa only [state,ite_eq_right eq] using ih (by omega)
  have law (r) : Sufficient read r B ↔ late r ⊆ (B : Set I) := by
    constructor
    · rintro all' j ⟨i,jm,time⟩; by_contra miss
      let f (v : I) (s : read v → Bool) := if v=j then true else
        if h : j ∈ read v then s ⟨j,h⟩ else false
      let x := fun _ : I => false
      have ne : i≠j := by intro e; subst j; omega
      have yes : state read r B f x (r j+1) j=true := by simp [state,f]
      have e := all' f x i; simp only [state,ite_true,eq_self] at e
      change j ∉ B at miss
      simp only [f,ite_eq_right ne,dite_eq_left jm,ite_eq_right miss,x] at e
      rw [after r f x _ j time,yes] at e; contradiction
    · intro req f x i; simp only [state,ite_true,eq_self]; apply congrArg; funext j
      by_cases saved : j.val ∈ B
      · simp [saved]
      · have le : r i ≤ r j := by by_contra! t; exact saved (req ⟨i,j.property,t⟩)
        simp [saved,prior r f x _ _ le]
  refine ⟨law,⟨?_,?_⟩⟩
  · rintro ⟨r,inj,h⟩; refine ⟨r,?_⟩; intro i j m ne no
    have different : r j≠r i := fun eq => ne (inj eq)
    by_contra! bad; exact no ((law r).1 h ⟨i,m,by omega⟩)
  · rintro ⟨t,order⟩; let N := Fintype.card I+1; let pos := Fintype.equivFin I
    let r := fun i => t i*N+(pos i).val
    have strict {i j} (h : t i < t j) : r i < r j := by
      have m := Nat.mul_le_mul_right N (show t i+1 ≤ t j from h)
      rw [Nat.add_mul,one_mul] at m; have si : (pos i).val < N := by dsimp [N]; omega
      dsimp [r]; omega
    refine ⟨r,?_,(law r).2 ?_⟩
    · intro i j e; have time : t i=t j := by
        rcases lt_trichotomy (t i) (t j) with l|eq|h
        · exact ((strict l).ne e).elim
        · exact eq
        · exact ((strict h).ne e.symm).elim
      apply pos.injective; apply Fin.ext; dsimp only [r] at e; rw [time] at e; omega
    · rintro j ⟨i,jm,lt⟩; by_contra miss
      have ne : j≠i := by intro e; subst j; omega
      exact (strict (order i j jm ne miss)).asymm lt

end SnapshotOrder
