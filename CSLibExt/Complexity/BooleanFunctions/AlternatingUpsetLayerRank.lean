/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Least monotone parity rank of a Boolean table -/

@[expose] public section
namespace ParityLayers
open Finset

/-- **A witness below an input is an increasing sequence alternating from a positive verdict.**
A zero-length witness is free. Each extra chosen point has the parity of its new
one-based position; consecutive different verdicts make consecutive points distinct.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean input tables.
This alternating certificate is local. Defined here. -/
def Chain {I : Type*} (f : Finset I → Bool) : Nat → Finset I → Prop
  | 0,_ => True | k+1,S => ∃ U ⊆ S,(if f U then 1 else 0)=(k+1)%2 ∧ Chain f k U

/-- **A monotone rank encodes the verdict by odd versus even membership depth.**
Its positive superlevel sets are nested upward-closed layers. Conversely counting
membership in such layers yields a monotone natural score.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the Boolean input
cube. The parity representation is local. Defined here. -/
def Codes {I : Type*} (f : Finset I → Bool) (g : Finset I → Nat) :=
  Monotone g ∧ ∀ S,g S%2=if f S then 1 else 0

/-- **The longest alternating witness gives the pointwise least rank and the minimum layer count.**
On finitely many variables, at each input the maximum witness length has the correct parity:
otherwise the input
itself could extend the witness. A monotone parity representation bounds the length
of every witness below it. At the greatest input the bound is attained and measures
the minimum number of alternating upward-closed layers.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean functions and circuits, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean decisions. The
sharp chain certificate and rank are local. Proved here. -/
theorem least {I : Type*} [Fintype I] (f : Finset I → Bool) :
    ∃ r : Finset I → Nat,Codes f r ∧
      (∀ S,IsGreatest {k | Chain f k S} (r S)) ∧
      (∀ g,Codes f g → ∀ S,r S ≤ g S) ∧
      IsLeast {n | ∃ g,Codes f g ∧ ∀ S,g S ≤ n} (r univ) := by
  classical
  have limit {g} (h : Codes f g) (k S) (w : Chain f k S) : k ≤ g S := by
    induction k generalizing S with
    | zero => omega
    | succ k ih => obtain ⟨U,us,p,old⟩ := w
                   have l := ih U old; have z := h.2 U; have m := h.1 us; omega
  let big := fun S : Finset I => 2*S.card+(if f S then 1 else 0)
  have code : Codes f big := by
    constructor
    · intro S T sub; by_cases eq : S=T
      · exact eq ▸ le_rfl
      · have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
        dsimp [big]; split_ifs <;> omega
    · intro S; cases eq : f S <;> simp [big,eq]
  let B := 2*Fintype.card I+1
  let cand := fun S => (range (B+1)).filter (fun k => Chain f k S)
  have incl k S (w : Chain f k S) : k ∈ cand S := by
    apply mem_filter.mpr; refine ⟨mem_range.mpr ?_,w⟩; have h := limit code k S w
    have m := Finset.card_le_univ S; dsimp [big] at h; dsimp [B]; split_ifs at h <;> omega
  have non S : (cand S).Nonempty := ⟨0,incl 0 S trivial⟩
  let r := fun S => (cand S).max' (non S)
  have hit S : Chain f (r S) S := (mem_filter.mp ((cand S).max'_mem (non S))).2
  have bound {S k} (h : Chain f k S) : k ≤ r S := (cand S).le_max' _ (incl k S h)
  have mono : Monotone r := by
    intro S T st; apply bound; have w := hit S; cases eq : r S with
    | zero => trivial
    | succ k => rw [eq] at w; obtain ⟨U,us,p,h⟩ := w; exact ⟨U,us.trans st,p,h⟩
  have fits : Codes f r := by
    refine ⟨mono,?_⟩; intro S; by_contra! bad
    have w : Chain f (r S+1) S := by
      refine ⟨S,Subset.rfl,?_,hit _⟩; split_ifs at * <;> omega
    have := bound w; omega
  refine ⟨r,fits,fun S => ⟨hit _,fun k w => bound w⟩,fun g h S => limit h _ _ (hit S),?_⟩
  exact ⟨⟨r,fits,fun S => mono (subset_univ S)⟩,
    fun _ ⟨g,c,b⟩ => (limit c _ _ (hit univ)).trans (b _)⟩

end ParityLayers
