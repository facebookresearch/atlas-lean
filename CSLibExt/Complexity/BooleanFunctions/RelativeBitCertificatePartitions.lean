/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Bit-pair certificates and star forests -/

@[expose] public section
namespace ParityBlocks
open Finset

/-- **A relative-bit certificate reads exclusive OR on the selected pairs.**
Coordinates have no separate absolute bit reference. The verdict is tested at one
specified input and must hold on every indistinguishable input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, Boolean inputs and certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input certificates.
The pairwise query menu is local. Defined here. -/
def Cert {I : Type*} (f : (I → Bool) → Bool) (x : I → Bool) (E : Finset (I × I)) :=
  ∀ y : I → Bool,(∀ e ∈ E,(x e.1 ^^ x e.2)=(y e.1 ^^ y e.2)) → f y=f x

/-- **Successful relative-bit queries can be replaced by a no-larger forest of stars.**
On finitely many coordinates, each block has a representative and uses one probe per
nonrepresentative. Flipping
an entire block preserves all relative readings there. A budget is feasible exactly
when some such partition with that cost preserves the verdict under every independent
choice of block flips. This includes an empty set of queries or coordinates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.1, Boolean inputs and certificate complexity, p. 213,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean inputs. The
partition reduction and exact budget are local. Proved here. -/
theorem budget {I : Type*} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) (x : I → Bool)
    (k : Nat) :
    let same := fun (E : Finset (I × I)) (z : I → Bool) => ∀ e ∈ E,z e.1=z e.2
    let moved := fun c : I → I => univ.filter (fun i => c i≠i)
    (∀ E,Cert f x E ↔ ∀ z,same E z → f (fun i => x i ^^ z i)=f x) ∧
      ((∃ E,E.card≤k ∧ Cert f x E) ↔ ∃ c : I → I,(∀ i,c (c i)=c i) ∧ (moved c).card≤k ∧
        ∀ z : I → Bool,f (fun i => x i ^^ z (c i))=f x) := by
  classical
  intro same moved
  have xorLaw (a b c d : Bool) : (a ^^ b)=(c ^^ d) ↔ (a ^^ c)=(b ^^ d) := by decide +revert
  have crit E : Cert f x E ↔ ∀ z,same E z → f (fun i => x i ^^ z i)=f x := by
    constructor
    · intro cert z eq; apply cert; intro e em; rw [xorLaw]; simp [eq e em]
    · intro test y obs; let z := fun i => x i ^^ y i
      have eq := test z (fun e m => (xorLaw ..).1 (obs e m)); simpa [z] using eq
  have partition (E : Finset (I × I)) : ∃ c : I → I,(∀ i,c (c i)=c i) ∧ (moved c).card≤E.card ∧
      ∀ z,same E z ↔ ∀ i,z i=z (c i) := by
    induction E using Finset.induction_on with
    | empty => exact ⟨id,fun _ => rfl,by simp [moved],by simp [same]⟩
    | @insert e E fresh ih =>
      obtain ⟨c,idem,sz,eq⟩ := ih
      let a := c e.1; let b := c e.2; let g := fun i => if c i=a then b else c i
      have gg i : g (g i)=g i := by by_cases t : a=b <;> by_cases u : c i=a <;> simp_all [g,a,b]
      have sub : moved g ⊆ insert a (moved c) := by
        intro i m; by_cases v : c i=i
        · apply mem_insert.mpr; left; have h := (mem_filter.mp m).2; by_contra no
          simp [g,v,no] at h
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,v⟩)
      have cost := (card_le_card sub).trans (card_insert_le ..)
      refine ⟨g,gg,by rw [card_insert_of_notMem fresh]; omega,?_⟩
      intro z; change (∀ p ∈ insert e E,z p.1=z p.2) ↔ _
      rw [forall_mem_insert]; change z e.1=z e.2 ∧ same E z ↔ _; rw [eq z]
      constructor
      · rintro ⟨v,old⟩ i; have ab : z a=z b := (old e.1).symm.trans (v.trans (old e.2))
        dsimp [g]; split_ifs with h; · exact (old i).trans (h ▸ ab)
        exact old i
      · intro h; have identical i : g (c i)=g i := by simp [g,idem]
        have old i := (h i).trans ((congrArg z (identical i)).symm.trans (h (c i)).symm)
        have cross : g e.1=g e.2 := by dsimp [g,a,b]; split_ifs <;> grind
        exact ⟨(h _).trans ((congrArg z cross).trans (h _).symm),old⟩
  refine ⟨crit,?_⟩; constructor
  · rintro ⟨E,lim,valid⟩; obtain ⟨c,idem,sz,part⟩ := partition E; refine ⟨c,idem,sz.trans lim,?_⟩
    intro z; apply (crit _).1 valid
    exact (part (fun i => z (c i))).2 (fun i => congrArg z (idem i).symm)
  · rintro ⟨c,_,sz,h⟩; let E := (moved c).image (fun i => (i,c i))
    refine ⟨E,card_image_le.trans sz,(crit _).2 ?_⟩; intro z eq
    have orig i : z i=z (c i) := by
      by_cases ci : c i=i; · rw [ci]
      exact eq (i,c i) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ci⟩))
    have fn : (fun i => x i ^^ z i)=(fun i => x i ^^ z (c i)) :=
      funext (fun i => congrArg (x i ^^ ·) (orig i))
    rw [fn]; exact h z

end ParityBlocks
