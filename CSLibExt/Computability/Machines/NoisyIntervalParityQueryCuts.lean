/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Corrupted tape interval reports and query-specific separating cuts -/

@[expose] public section
namespace ParityCut
open Finset

/-- **An interval report is the exclusive-or of its endpoint prefix bits.**
A tape is represented by prefix parities anchored at zero. The cell between
consecutive cuts has the exclusive-or of the two values, so arbitrary anchored
prefix bits represent arbitrary binary tape contents.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered tape addresses. The parity reports are local. Defined here. -/
def report {V : Type*} (x : V → Bool) (a b : V) := xor (x a) (x b)

/-- **Separating cuts give exactly the error budget for one requested parity.**
Measurements have labelled indices, so parallel copies count separately. Only the
surviving indices are available. A common observation with at most $t$ flipped bits
on each of two competing tapes can hide their different answers precisely when
some cut separating the query endpoints crosses at most $2t$ surviving records.
Thus other parts of the tape can remain unrecoverable. Loops and empty sets of
surviving reports are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape positions. The noisy-query criterion is local. Proved here. -/
theorem robust {V J : Type*} [Finite V] [DecidableEq V]
    (root a b : V) (edge : J → V × V) (kept : Finset J) (t : Nat) :
    let obs := fun x i => report x (edge i).1 (edge i).2
    let diff := fun (u v : J → Bool) => kept.filter (fun j => u j≠v j)
    let side := fun (S : Finset V) v => decide (v ∈ S)
    let sep := fun S => side S a≠side S b
    (∀ x y : V → Bool,x root=false → y root=false → ∀ z : J → Bool,
      (diff (obs x) z).card≤t → (diff (obs y) z).card≤t → report x a b=report y a b) ↔
      ∀ S : Finset V,sep S →
        2*t < (kept.filter (fun j => side S (edge j).1≠side S (edge j).2)).card := by
  classical
  let _ := Fintype.ofFinite V
  intro obs diff side sep
  have midpoint (u v : J → Bool) : (∃ z,(diff u z).card≤t ∧ (diff v z).card≤t) ↔
      (diff u v).card≤2*t := by
    constructor
    · rintro ⟨z,l,r⟩; have sub : diff u v ⊆ diff u z ∪ diff v z := by
        intro i im; obtain ⟨k,ne⟩ := mem_filter.mp im; by_cases e : u i=z i
        · exact mem_union_right _ (mem_filter.mpr ⟨k,fun eq => ne (e.trans eq.symm)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨k,e⟩)
      have bound := (card_le_card sub).trans (card_union_le ..); omega
    · intro small; let D := diff u v
      obtain ⟨S,sd,sz⟩ := exists_subset_card_eq (min_le_left D.card t)
      let z (j : J) := if j ∈ S then v j else u j
      have e : diff u z=S := by
        ext i; by_cases m : i ∈ S
        · have a := mem_filter.mp (sd m); simp [diff,z,m,a.1,a.2]
        · simp [diff,z,m]
      have f : diff v z=D \ S := by
        ext i; by_cases m : i ∈ S <;> simp [diff,z,D,m,ne_comm]
      refine ⟨z,?_,?_⟩; · rw [e,sz]; exact min_le_right ..
      rw [f,card_sdiff_of_subset sd,sz]; dsimp [D] at *; omega
  have xorEq (x y z u : Bool) : xor x y≠xor z u ↔ xor x z≠xor y u := by
    cases x <;> cases y <;> cases z <;> cases u <;> decide
  constructor
  · intro unique S apart; by_contra! low
    let x (_ : V) := false; let y (i : V) := xor (side S i) (side S root)
    have f (i j) : report y i j=xor (side S i) (side S j) := by
      dsimp [y,report]; cases side S i <;> cases side S j <;> cases side S root <;> rfl
    have low' : (diff (obs x) (obs y)).card≤2*t := by
      convert low using 1; congr 1; ext j; simp only [diff,obs,mem_filter,f]
      cases h : side S (edge j).1 <;> cases g : side S (edge j).2 <;> simp [report,x]
    obtain ⟨z,l,r⟩ := (midpoint ..).2 low'; have eq := unique x y rfl (by simp [y]) z l r
    apply apart; rw [f] at eq; dsimp [report,x] at eq
    cases h : side S a <;> cases k : side S b <;> simp_all
  · intro strong x y _ _ z l r; by_contra ne
    let S := univ.filter (fun i : V => xor (x i) (y i)=true)
    have se (i) : side S i=xor (x i) (y i) := by
      cases a : x i <;> cases b : y i <;> simp [side,S,a,b]
    have apart : sep S := by dsimp [sep]; rw [se,se]; exact (xorEq ..).1 ne
    have e : diff (obs x) (obs y)=kept.filter (fun j => side S (edge j).1≠side S (edge j).2) := by
      ext j; simp only [diff,mem_filter,se,obs,report,xorEq]
    have low := (midpoint ..).1 ⟨z,l,r⟩; rw [e] at low; have := strong S apart; omega

/-- **Anchored prefix bits are lossless coordinates for a binary tape.**
A tape cell is the exclusive-or of consecutive prefix bits. Conversely any sequence
of prefix bits starting at false describes exactly one tape. Reading any finite
interval means taking the exclusive-or of precisely its cells, including false for
an empty interval.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the tape addresses. The coordinate identity is local. Proved here. -/
theorem coordinates :
    let scan (x : Nat → Bool) (l k : Nat) := Nat.rec (motive:=fun _ => Bool) false
      (fun j v => xor v (x (l+j))) k
    (∀ p : Nat → Bool,p 0=false → ∃! x : Nat → Bool,∀ i,scan x 0 i=p i) ∧
      ∀ (x : Nat → Bool) l k,scan x l k=report (scan x 0) l (l+k) := by
  intro scan
  have rec' (x : Nat → Bool) (l k : Nat) : scan x l (k+1)=xor (scan x l k) (x (l+k)) := rfl
  constructor
  · intro p hp; let x (i) := xor (p i) (p (i+1))
    have read' (i) : scan x 0 i=p i := by
      induction i with
      | zero => exact hp.symm
      | succ i ih => rw [rec',ih,Nat.zero_add]; dsimp [x]; cases p i <;> cases p (i+1) <;> rfl
    refine ⟨x,read',?_⟩; intro y h; funext i; have e := h (i+1); rw [rec',h,Nat.zero_add] at e
    have cancel (a b c : Bool) (h : xor a b=c) : b=xor a c := by
      cases a <;> cases b <;> cases c <;> simp_all
    exact cancel _ _ _ e
  · intro x l k; induction k with
    | zero => change false=report (scan x 0) l l; simp [report]
    | succ k ih => rw [rec',ih]; dsimp only [report]; rw [Nat.add_succ,rec',Nat.zero_add]
                   cases scan x 0 l <;> cases scan x 0 (l+k) <;> cases x (l+k) <;> rfl

end ParityCut
