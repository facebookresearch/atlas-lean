/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Robust comparison certificates for a weak order -/

@[expose] public section
namespace OrderAudit
open Finset

/-- **A comparison agrees if both directions of the weak inequality agree.**
Together the two bits distinguish a tie from either strict direction.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source defines probes of an input. These three-way probes are local. Defined here. -/
def Same {I : Type*} (r s : I → Int) (x y : I) :=
  (r x ≤ r y ↔ s x ≤ s y) ∧ (r y ≤ r x ↔ s y ≤ s x)

/-- **Even after erasures, agreeing with all retained probes must force the whole weak order.**
A comparison may occur repeatedly under different probe names.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source supplies input certificates. The erased comparison model is local. Defined here. -/
def Robust {I J : Type*} (r : I → Int) (P : J → I × I) (t : Nat) :=
  ∀ (B : Finset J), B.card ≤ t → ∀ s : I → Int,(∀ j,j ∉ B → Same r s (P j).1 (P j).2) →
    ∀ x y,Same r s x y

/-- **Tied-class cuts and consecutive rank boundaries exactly control the erasure budget.**
Ranks are dense, so each named rank is occupied. Every genuine split of a tied class
must be crossed by more probes than may be erased, counting only within-class probes.
Each consecutive rank pair needs the same strict bound, in either orientation. No
other class pairs need direct probes. Violating a condition gives a split or merge
alternative with all its changed readings erasable.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, certificates, p. 213, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source supplies certificates. The weak-order and erasure criterion is local. Proved here. -/
theorem cuts {I J : Type*} [Finite I] [Fintype J] [DecidableEq I] {n : Nat} (r : I → Fin n)
    (onto : Function.Surjective r) (P : J → I × I) (t : Nat) :
    let level := fun i => ((r i).val : Int)
    let cut := fun (a : Fin n) (U : Finset I) => univ.filter (fun j => r (P j).1=a ∧ r (P j).2=a ∧
      ¬((P j).1 ∈ U ↔ (P j).2 ∈ U))
    let gap := fun (a b : Fin n) => univ.filter (fun j =>
      (r (P j).1=a ∧ r (P j).2=b) ∨ (r (P j).1=b ∧ r (P j).2=a))
    Robust level P t ↔
      (∀ a U,(∃ x ∈ U,r x=a) → (∃ y ∉ U,r y=a) → t < (cut a U).card) ∧
      ∀ a b,a.val+1=b.val → t < (gap a b).card := by
  classical
  let _ := Fintype.ofFinite I
  intro level cut gap
  have score (a b : Fin n) : (a.val : Int) ≤ b.val ↔ a ≤ b := by exact_mod_cast Iff.rfl
  constructor
  · intro robust; constructor
    · rintro a U ⟨x,xm,rx⟩ ⟨y,ym,ry⟩; by_contra! small
      let s := fun i => 2*level i+(if r i=a ∧ i ∈ U then 1 else 0)
      have same := robust _ small s (by
        intro j jm; let x := (P j).1; let y := (P j).2
        have ok : ¬(r x=a ∧ r y=a ∧ ¬(x ∈ U ↔ y ∈ U)) := fun h =>
          jm (mem_filter.mpr ⟨mem_univ _,h⟩)
        change Same level s x y; dsimp only [Same,s,level]; split_ifs <;>
          first | omega | (simp only [Fin.ext_iff] at *; grind)) x y
      dsimp only [Same,s,level] at same; simp [rx,ry,xm,ym] at same
    · intro a b step; by_contra! small
      let s := fun i => if r i=b then (a.val : Int) else level i
      have good := robust _ small s (by
        intro j jm; let x := (P j).1; let y := (P j).2
        have ok : ¬((r x=a ∧ r y=b) ∨ (r x=b ∧ r y=a)) := fun h =>
          jm (mem_filter.mpr ⟨mem_univ _,h⟩)
        change Same level s x y; dsimp only [Same,s,level]
        simp only [Fin.ext_iff] at *; split_ifs <;> omega)
      obtain ⟨x,rx⟩ := onto a; obtain ⟨y,ry⟩ := onto b
      have e := good x y; dsimp only [Same,s,level] at e
      have ne : a≠b := fun h => by subst b; omega
      simp [rx,ry,ne] at e; omega
  · rintro ⟨within,between⟩ B small s agree
    have survive {T : Finset J} (big : t < T.card) : ∃ j ∈ T,j ∉ B := by
      by_contra! h; have v := card_le_card (show T ⊆ B from h); omega
    have tie {x y} (eq : r x=r y) : s x=s y := by
      suffices order : ∀ x y,r x=r y → s x ≤ s y from le_antisymm (order x y eq) (order y x eq.symm)
      clear eq x y; intro x y eq; by_contra! bad
      let U := univ.filter (fun i => s i ≤ s y)
      obtain ⟨j,jm,seen⟩ := survive (within (r y) U ⟨y,by simp [U],rfl⟩
        ⟨x,by simp [U,bad.not_ge],eq⟩)
      obtain ⟨a,b,sep⟩ := (mem_filter.mp jm).2; have cmp := agree j seen
      have er : level (P j).1=level (P j).2 := by dsimp [level]; rw [a,b]
      have same := le_antisymm (cmp.1.mp er.le) (cmp.2.mp er.ge); simp [U,same] at sep
    choose rep repEq using onto
    let g (a : Fin n) := s (rep a)
    have at' (x) : s x=g (r x) := tie (repEq _).symm
    have adjacent (a b : Fin n) (step : a.val+1=b.val) : g a < g b := by
      obtain ⟨j,jm,seen⟩ := survive (between a b step); have cmp := agree j seen
      rcases (mem_filter.mp jm).2 with ⟨p,q⟩|⟨p,q⟩ <;>
        dsimp only [Same,level] at cmp <;> rw [at' (P j).1,at' (P j).2,p,q] at cmp <;> omega
    have chain (m) (a b : Fin n) (d : b.val=a.val+m+1) : g a < g b := by
      induction m generalizing b with
      | zero => exact adjacent _ _ (by omega)
      | succ m ih => let c : Fin n := ⟨b.val-1,by omega⟩
                     exact (ih c (by dsimp [c]; omega)).trans (adjacent c b (by dsimp [c]; omega))
    have inc : StrictMono g := fun a b lt => chain (b.val-a.val-1) a b (by omega)
    intro x y; dsimp [Same,level]; rw [at' x,at' y,inc.le_iff_le,inc.le_iff_le]
    exact ⟨score ..,score ..⟩

end OrderAudit
