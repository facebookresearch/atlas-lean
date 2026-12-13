/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Independent coordinate blocks of a Boolean acceptance relation -/

@[expose] public section
namespace SpliceBlocks
open Finset

/-- **A splice takes the coordinates in the mask from the first row and the rest from the second.**
Rows are represented by their sets of true coordinates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean inputs. This
mask operation is local. Defined here. -/
def splice {I : Type*} [DecidableEq I] (m x y : Finset I) := (x ∩ m) ∪ (y \ m)

/-- **A mask splits a table if every splice of accepted rows remains accepted.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives Boolean functions. The
independent-split condition is local. Defined here. -/
def Legal {I : Type*} [DecidableEq I] (F : Finset (Finset I)) (m : Finset I) :=
  ∀ x ∈ F,∀ y ∈ F,splice m x y ∈ F

open scoped Classical in
/-- **The finest legal blocks and their projections recover the acceptance table.**
On a finite coordinate set, two coordinates belong to one block if every legal splice mask treats
them alike.
A mask is legal exactly when it contains the entire block of every member. The row
test is then independent across blocks: matching some accepted row on each block
is sufficient for acceptance. A nonempty table is assumed in the row test to cover
also the case of no variables.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean inputs. The
canonical factor blocks and row test are local. Proved here. -/
theorem factors {I : Type*} [Fintype I] [DecidableEq I] (F : Finset (Finset I)) :
    let B := fun i : I => univ.filter (fun j => ∀ m,Legal F m → (i ∈ m ↔ j ∈ m))
    (∀ i,Legal F (B i)) ∧ (∀ m,Legal F m ↔ ∀ i ∈ m,B i ⊆ m) ∧
      ∀ x,F.Nonempty → (x ∈ F ↔ ∀ i,∃ y ∈ F,x ∩ B i=y ∩ B i) := by
  classical
  intro B
  have self i : i ∈ B i := mem_filter.mpr ⟨mem_univ _,fun _ _ => Iff.rfl⟩
  have cp {m} (h : Legal F m) : Legal F mᶜ := by
    intro x xm y ym; convert h y ym x xm using 1; ext j; simp [splice]; tauto
  have both {a b} (l : Legal F a) (r : Legal F b) : Legal F (a ∩ b) := by
    intro x xm y ym; convert l _ (r x xm y ym) y ym using 1; ext j; simp [splice]; tauto
  have empty : Legal F ∅ := by intro x _ y ym; simpa [splice] using ym
  have top : Legal F univ := by simpa using cp empty
  have join {a b} (l : Legal F a) (r : Legal F b) : Legal F (a ∪ b) := by
    simpa using cp (both (cp l) (cp r))
  let C (i : I) (K : Finset (Finset I)) := univ.filter (fun j => ∀ m ∈ K,i ∈ m → j ∈ m)
  have part i (K : Finset (Finset I)) (good : ∀ m ∈ K,Legal F m) : Legal F (C i K) := by
    induction K using Finset.induction_on with
    | empty => simpa [C] using top
    | @insert m K _ ih =>
      have rec' := ih (fun t tm => good t (mem_insert_of_mem tm)); by_cases im : i ∈ m
      · have eq : C i (insert m K)=m ∩ C i K := by ext; simp [C,im]
        rw [eq]; exact both (good _ (mem_insert_self ..)) rec'
      · simpa [C,im] using rec'
  let all' := univ.filter (Legal F)
  have block i : Legal F (B i) := by
    have eq : B i=C i all' := by
      ext j; simp only [B,C,all',mem_filter,mem_univ,true_and]; constructor
      · intro h m legal; exact (h m legal).1
      · intro h m legal; refine ⟨h m legal,?_⟩; intro jm; by_contra no
        exact mem_compl.mp (h mᶜ (cp legal) (mem_compl.mpr no)) jm
    rw [eq]; exact part _ _ (fun _ m => (mem_filter.mp m).2)
  have unions (m : Finset I) : Legal F (m.biUnion B) := by
    induction m using Finset.induction_on with
    | empty => simpa using empty
    | insert a u _ ih => rw [biUnion_insert]; exact join (block a) ih
  refine ⟨block,?_,?_⟩
  · intro m; constructor
    · intro legal i im j jm; exact ((mem_filter.mp jm).2 m legal).mp im
    · intro closed; have eq : m.biUnion B=m := by
        ext j; rw [mem_biUnion]; exact ⟨fun ⟨i,im,jm⟩ => closed i im jm,fun jm => ⟨j,jm,self j⟩⟩
      exact eq ▸ unions m
  · intro x non; constructor
    · intro xm i; exact ⟨x,xm,rfl⟩
    · intro local'; have build (u : Finset I) : ∃ z ∈ F,∀ j ∈ u,(j ∈ z ↔ j ∈ x) := by
        induction u using Finset.induction_on with
        | empty => obtain ⟨z,m⟩ := non; exact ⟨z,m,by simp⟩
        | insert i u _ ih =>
          obtain ⟨z,zm,old⟩ := ih; obtain ⟨y,ym,same⟩ := local' i
          refine ⟨_,block i y ym z zm,?_⟩; intro j jm; by_cases bj : j ∈ B i
          · have e := Finset.ext_iff.mp same j
            have q : j ∈ y ↔ j ∈ x := by simpa [bj] using e.symm
            simpa [splice,bj] using q
          · have ju : j ∈ u := (mem_insert.mp jm).resolve_left (fun h => bj (h ▸ self i))
            simpa [splice,bj] using old j ju
      obtain ⟨z,zm,same⟩ := build univ; have eq : z=x := Finset.ext (fun j => same j (mem_univ _))
      exact eq ▸ zm

end SpliceBlocks
