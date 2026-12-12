/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Mandatory arrival intervals for a named probing layout -/

@[expose] public section
namespace ParkingDeps
open Finset Relation

/-- **Each named key must reach its assigned address as the first free cell at or above home.**
Arrival times are distinct; at a key's arrival the earlier keys occupy their own
specified final addresses. This is forward probing on a line without wrapping.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered tape cells. The inverse layout model is local. Defined here. -/
def Parks {n : Nat} (home : Fin n → Fin n) (time : Fin n → Nat) :=
  Function.Injective time ∧ ∀ j,IsLeast {k | home j≤k ∧ time j≤time k} j

/-- **The compulsory predecessors of a named final cell form one interval ending there.**
Every key starts no farther right than its assigned cell. With the key itself included,
the interval is exactly the transitive closure of the earlier cells inspected before
landing. One realizing arrival order puts every cell outside that interval after the
key, so this is a simultaneous witness, not just a separate order for each outsider.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed cells. The forced arrival interval is local. Proved here. -/
theorem interval {n : Nat} (home : Fin n → Fin n) (valid : ∀ j, home j ≤ j) (j : Fin n) :
    let dep := fun a b : Fin n => home a≤b ∧ b < a
    let anc := ReflTransGen dep j
    ∃ lo : Fin n,(∀ k,anc k ↔ lo≤k ∧ k≤j) ∧
      (∀ k,anc k ↔ ∀ t,Parks home t → t k≤t j) ∧
      ∃ t,Parks home t ∧ ∀ k,¬anc k → t j<t k := by
  classical
  intro dep anc
  have iffP (t : Fin n → Nat) : Parks home t ↔ Function.Injective t ∧ ∀ a b,dep a b → t b<t a := by
    constructor
    · rintro ⟨inj,h⟩; refine ⟨inj,?_⟩; rintro a b ⟨hb,ba⟩; by_contra! no
      exact ba.not_ge ((h a).2 ⟨hb,no⟩)
    · rintro ⟨inj,h⟩; refine ⟨inj,fun a => ⟨⟨valid a,le_rfl⟩,?_⟩⟩
      rintro b ⟨hb,tm⟩; by_contra! ba; exact tm.not_gt (h _ _ ⟨hb,ba⟩)
  have fan {k : Fin n} (path : anc k) : k≤j ∧ ∀ v,k≤v → v≤j → anc v := by
    induction path with
    | refl => exact ⟨le_rfl,fun v h l => (le_antisymm h l) ▸ ReflTransGen.refl⟩
    | @tail a b prev edge ih =>
      refine ⟨edge.2.le.trans ih.1,?_⟩; intro v bv vj
      by_cases av : a≤v; · exact ih.2 v av vj
      exact prev.tail ⟨edge.1.trans bv,lt_of_not_ge av⟩
  let S := univ.filter anc; have jm : j ∈ S := mem_filter.mpr ⟨mem_univ _,.refl⟩
  let lo := S.min' ⟨j,jm⟩; have low : anc lo := (mem_filter.mp (min'_mem S ⟨j,jm⟩)).2
  let t := fun k : Fin n => if anc k then k.val else n+k.val
  have inj : Function.Injective t := by
    intro a b e; apply Fin.ext; dsimp [t] at e; split_ifs at e <;> omega
  have parks : Parks home t := (iffP t).2 ⟨inj,by
    intro a b h; have ba := h.2; by_cases aa : anc a
    · have bb : anc b := aa.tail h; dsimp only [t]; rw [ite_eq_left bb,ite_eq_left aa]; omega
    · dsimp [t]; split_ifs <;> omega⟩
  have late k (no : ¬anc k) : t j<t k := by
    have aj : anc j := .refl; simp [t,aj,no]; omega
  refine ⟨lo,fun k => ⟨fun a => ⟨min'_le S _ (mem_filter.mpr ⟨mem_univ _,a⟩),(fan a).1⟩,
    fun h => (fan low).2 k h.1 h.2⟩,?_,t,parks,late⟩
  intro k; constructor
  · intro path s ok; induction path with
    | refl => rfl
    | tail _ edge ih => exact ((iffP s).1 ok).2 _ _ edge |>.le.trans ih
  · intro h; by_contra no; exact (late _ no).not_ge (h t parks)

end ParkingDeps
