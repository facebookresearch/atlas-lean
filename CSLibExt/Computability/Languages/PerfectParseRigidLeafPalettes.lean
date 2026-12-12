/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Rigid leaf-color palettes on perfect binary parses -/

@[expose] public section
namespace RigidPalette
open Finset

/-- **A height-zero drawing is a color, and a taller drawing is an ordered pair of drawings.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered binary parse shapes. The palette model is local. Defined here. -/
def Drawing (k : Nat) : Nat → Type | 0 => Fin k | h+1 => Drawing k h × Drawing k h

/-- **An unordered reading stores the set of child readings at each known height.**
A singleton child set means both readings were identical because every fork is binary.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary forks. The recursive code is local. Defined here. -/
def Code (k : Nat) : Nat → Type | 0 => Fin k | h+1 => Finset (Code k h)

/-- **A drawing reports its leaf colors with the order of siblings forgotten.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary parses. The unordered readout is local. Defined here. -/
noncomputable def read {k : Nat} : (h : Nat) → Drawing k h → Code k h
  | 0,c => c | h+1,t => by classical exact ({read h t.1,read h t.2} : Finset (Code k h))

/-- **Two drawings agree up to local exchanges if their child pairs agree in either order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered children. The exchange relation is local. Defined here. -/
def Same {k : Nat} : (h : Nat) → Drawing k h → Drawing k h → Prop
  | 0,a,b => a=b
  | h+1,a,b => (Same h a.1 b.1 ∧ Same h a.2 b.2) ∨ (Same h a.1 b.2 ∧ Same h a.2 b.1)

/-- **Equality of unordered readouts detects exactly equality up to independent child exchanges.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
binary parses. The readout characterization is local. Proved here. -/
theorem exchange {k : Nat} (h : Nat) (a b : Drawing k h) : read h a=read h b ↔ Same h a b := by
  classical
  induction h with
  | zero => rfl
  | succ h ih =>
    change ({read h a.1,read h a.2} : Finset _)={read h b.1,read h b.2} ↔ _
    simp only [Same,←ih]
    set x := read h a.1; set y := read h a.2; set u := read h b.1; set v := read h b.2
    constructor
    · intro e
      have xm : x ∈ ({u,v} : Finset _) := e ▸ Finset.mem_insert_self ..
      have ym : y ∈ ({u,v} : Finset _) := e ▸ (by simp)
      have um : u ∈ ({x,y} : Finset _) := e.symm ▸ Finset.mem_insert_self ..
      have vm : v ∈ ({x,y} : Finset _) := e.symm ▸ (by simp)
      simp only [mem_insert,mem_singleton] at xm ym um vm; grind
    · rintro (⟨e,f⟩|⟨e,f⟩)
      · rw [e,f]
      · rw [e,f]; exact pair_comm ..

/-- **A rigid drawing has rigid child drawings that cannot be exchanged without detection.**
A leaf is rigid. A pair of indistinguishable unordered child readings would permit a
swap of the children followed by exchanges inside them preserving all observed colors.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered children. The rigidity predicate is local. Defined here. -/
def Free {k : Nat} : (h : Nat) → Drawing k h → Prop
  | 0,_ => True | h+1,t => Free h t.1 ∧ Free h t.2 ∧ read h t.1≠read h t.2

/-- **Rigid unordered readings form the two-element subsets of the preceding rigid palette.**
The exact count starts at the alphabet size and iterates the map taking a number to
its binomial coefficient of order two. Three colors suffice at every height and give
exactly three rigid readings throughout. Two colors cannot work at height two.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. The rigidity census is local. Proved here. -/
theorem census (k : Nat) :
    let count := fun h => (fun n : Nat => n.choose 2)^[h] k
    (∀ h,∃ S : Finset (Code k h),(∀ v,v ∈ S ↔ ∃ t : Drawing k h,Free h t ∧ read h t=v) ∧
      S.card=count h) ∧ ((∀ h,∃ t : Drawing k h,Free h t) ↔ 3≤k) ∧
      (k=3 → ∀ h,count h=3) := by
  classical
  intro count
  have list' h : ∃ S : Finset (Code k h),
      (∀ v,v ∈ S ↔ ∃ t : Drawing k h,Free h t ∧ read h t=v) ∧ S.card=count h := by
    induction h with
    | zero =>
      refine ⟨(univ : Finset (Fin k)),?_,?_⟩
      · intro v; exact ⟨fun _ => ⟨v,trivial,rfl⟩,fun _ => @mem_univ (Fin k) _ v⟩
      · exact Fintype.card_fin k
    | succ h ih =>
      obtain ⟨S,mem,size⟩ := ih; refine ⟨S.powersetCard 2,?_,?_⟩
      · intro v; constructor
        · intro vm; obtain ⟨sub,two⟩ := mem_powersetCard.mp vm
          obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp two
          have am : a ∈ S := sub (eq ▸ by simp); have bm : b ∈ S := sub (eq ▸ by simp)
          obtain ⟨x,fx,ex⟩ := (mem a).1 am; obtain ⟨y,fy,ey⟩ := (mem b).1 bm
          refine ⟨(x,y),⟨fx,fy,by simpa [ex,ey] using ab⟩,?_⟩
          change ({read h x,read h y} : Finset _)=v; rw [ex,ey,eq]
        · rintro ⟨⟨x,y⟩,⟨fx,fy,ne⟩,rfl⟩; apply mem_powersetCard.mpr
          change ({read h x,read h y} : Finset _) ⊆ S ∧ _
          refine ⟨?_,card_pair ne⟩; intro v vm
          rcases mem_insert.mp vm with e|m
          · exact e ▸ (mem _).2 ⟨x,fx,rfl⟩
          · exact (mem_singleton.mp m) ▸ (mem _).2 ⟨y,fy,rfl⟩
      · calc (S.powersetCard 2).card=S.card.choose 2 := card_powersetCard ..
             _ = count (h+1) := by
               rw [size]; exact (Function.iterate_succ_apply' (fun n : Nat => n.choose 2) h k).symm
  refine ⟨list',?_,?_⟩
  · constructor
    · intro all'; obtain ⟨S,mem,sz⟩ := list' 2; obtain ⟨t,ok⟩ := all' 2
      have pos := card_pos.mpr (show S.Nonempty from ⟨_,(mem _).2 ⟨t,ok,rfl⟩⟩)
      by_contra! small
      have bad : (k.choose 2).choose 2=0 := by interval_cases k <;> decide
      change S.card=(k.choose 2).choose 2 at sz; omega
    · intro enough h; have grow h : 3≤count h := by
        induction h with
        | zero => exact enough
        | succ h ih => change 3≤(fun n : Nat => n.choose 2)^[h+1] k
                       rw [Function.iterate_succ_apply']; exact Nat.choose_le_choose 2 ih
      obtain ⟨S,mem,sz⟩ := list' h
      obtain ⟨v,vm⟩ := card_pos.mp (by have := grow h; omega : 0<S.card)
      obtain ⟨t,ok,_⟩ := (mem v).1 vm; exact ⟨t,ok⟩
  · rintro rfl h; induction h with
    | zero => rfl
    | succ h ih => change (fun n : Nat => n.choose 2)^[h+1] 3=3
                   rw [Function.iterate_succ_apply']; change (count h).choose 2=3; rw [ih]; decide

end RigidPalette
