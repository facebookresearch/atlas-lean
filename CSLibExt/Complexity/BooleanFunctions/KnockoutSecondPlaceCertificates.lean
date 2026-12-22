/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Second-place ambiguity after single-elimination comparisons -/

@[expose] public section
namespace RunnerUp
open Finset Function

/-- **A compatible ranking makes the champion greatest and every recorded loss truthful.**
Each other key has one eliminator. Additional directed comparisons list the weaker key
first. Numerical scores must be distinct but need not be consecutive ranks.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes Boolean observations
along decision paths. Defined here. -/
def Fits {I : Type*} (champ : I) (beat : I → I) (E : Finset (I × I)) (v : I → Nat) :=
  Injective v ∧ (∀ i,i≠champ → v i < v champ ∧ v i < v (beat i)) ∧ ∀ e ∈ E,v e.1<v e.2

/-- **A runner-up outranks every key other than itself and the champion.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the binary observation
setting. Defined here. -/
def Second {I : Type*} (champ b : I) (v : I → Nat) :=
  b≠champ ∧ ∀ i,i≠champ → i≠b → v i < v b

/-- **Second-place certificates must remove all but one of the champion's direct opponents.**
For a nonempty finite key set with a truthful single-elimination record, and any
additional truthful comparisons, a key can rank second exactly when it lost directly
to the champion and no extra comparison shows a loss to another key besides the
champion. To certify a true runner-up takes exactly one fewer extra comparisons than
the number of the champion's direct opponents. This is a minimum certificate size,
not a claim about identifying the maximum from no records.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary query outcomes.
Proved here. -/
theorem certificates {I : Type*} [Fintype I] [DecidableEq I] (champ : I) (beat : I → I)
    (v : I → Nat) (consistent : Fits champ beat ∅ v) :
    let C := univ.filter (fun i => i≠champ ∧ beat i=champ)
    let can := fun (E : Finset (I × I)) b => ∃ u,Fits champ beat E u ∧ Second champ b u
    (∀ E : Finset (I × I),(∀ e ∈ E,v e.1<v e.2) → ∀ b,can E b ↔
      b ∈ C ∧ ∀ j,(b,j) ∈ E → j=champ) ∧
    ∀ b,Second champ b v → IsLeast {n | ∃ E : Finset (I × I),E.card=n ∧
      (∀ e ∈ E,v e.1<v e.2) ∧ ∀ j,can E j ↔ j=b} (C.card-1) := by
  classical
  intro C can
  have cm (i) : i ∈ C ↔ i≠champ ∧ beat i=champ := by simp [C]
  have needed (E : Finset (I × I)) (b) (h : can E b) : b ∈ C ∧ ∀ j,(b,j) ∈ E → j=champ := by
    obtain ⟨u,⟨_,wins,extra⟩,ne,sec⟩ := h; have lost := (wins b ne).2
    refine ⟨(cm _).2 ⟨ne,?_⟩,?_⟩
    · by_contra notc; have nb : beat b≠b := by intro eq; rw [eq] at lost; omega
      have := sec _ notc nb; omega
    · intro j jm; have less := extra _ jm; change u b<u j at less; by_contra nc
      have nb : j≠b := by intro eq; subst j; omega
      have := sec _ nc nb; omega
  have law (E : Finset (I × I)) (es : ∀ e ∈ E,v e.1<v e.2) (b) : can E b ↔
      b ∈ C ∧ ∀ j,(b,j) ∈ E → j=champ := by
    refine ⟨needed E b,?_⟩; rintro ⟨bc,ok⟩; obtain ⟨ne,root⟩ := (cm _).1 bc
    let N := univ.sup v+1; have low (i) : v i < N := Nat.lt_succ_of_le (le_sup (mem_univ _))
    let u (i) := if i=champ then N+1 else if i=b then N else v i
    have top (i) (nc : i≠champ) : u i<u champ := by
      simp [u,nc]; split_ifs <;> have := low i <;> omega
    have second (i) (nc : i≠champ) (nb : i≠b) : u i<u b := by simp [u,nc,nb,ne,low]
    have lift (i j) (lt : v i < v j) (nc : i≠champ) (ib : i=b → j=champ) : u i<u j := by
      by_cases jc : j=champ; · subst j; exact top _ nc
      have na : i≠b := fun e => jc (ib e)
      by_cases jb : j=b; · subst j; exact second _ nc na
      simp [u,nc,na,jc,jb,lt]
    refine ⟨u,⟨?_,fun i nc => ⟨top _ nc,
      lift _ _ (consistent.2.1 i nc).2 nc (by rintro rfl; exact root)⟩,?_⟩,ne,second⟩
    · intro i j eq; have vi := low i; have vj := low j; dsimp [u] at eq
      split_ifs at eq <;> grind [consistent.1.eq_iff]
    · rintro ⟨i,j⟩ jm; have lt := es _ jm; change v i < v j at lt
      apply lift i j lt _ (by rintro rfl; exact ok _ jm)
      intro ic; subst i; by_cases jc : j=champ; · subst j; omega
      have := (consistent.2.1 j jc).1; omega
  refine ⟨law,?_⟩; intro b h
  have bc := (needed ∅ b ⟨v,consistent,h⟩).1
  let E := (C.erase b).image (fun i => (i,b))
  have count : E.card=C.card-1 := by rw [show E.card=(C.erase b).card from card_image_of_injective _
                                           (fun i j e => congrArg Prod.fst e),card_erase_of_mem bc]
  have truthful : ∀ e ∈ E,v e.1<v e.2 := by
    intro e em; obtain ⟨i,im,rfl⟩ := mem_image.mp em
    obtain ⟨nb,ic⟩ := mem_erase.mp im; exact h.2 i ((cm i).1 ic).1 nb
  constructor
  · refine ⟨E,count,truthful,?_⟩; intro j; constructor
    · intro cj; obtain ⟨jc,safe⟩ := (law E truthful j).1 cj; by_contra jb
      exact h.1 (safe b (mem_image_of_mem _ (mem_erase.mpr ⟨jb,jc⟩)))
    · rintro rfl; exact ⟨v,⟨consistent.1,consistent.2.1,truthful⟩,h⟩
  · rintro _ ⟨T,rfl,valid,unique⟩
    have incl : C.erase b ⊆ T.image Prod.fst := by
      intro i im; obtain ⟨ib,ic⟩ := mem_erase.mp im; by_contra no
      apply ib; apply (unique i).1; apply (law T valid i).2; refine ⟨ic,?_⟩
      intro j jm; exact (no (mem_image_of_mem Prod.fst jm)).elim
    have cap := (card_le_card incl).trans card_image_le; rwa [card_erase_of_mem bc] at cap

end RunnerUp
