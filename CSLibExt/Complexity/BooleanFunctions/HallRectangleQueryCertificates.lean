/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Exact entry certificates for bipartite perfect matching -/

@[expose] public section
namespace HallQueries
open Finset

/-- **A matrix contains a matching when the ones include a permutation transversal.**
Rows and columns are independent copies of the same finite index type.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.2.3, bipartite perfect matching as a permutation, pp. 119–120,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the permutation
description of a perfect matching. Defined here. -/
def Matches {I : Type*} (G : Finset (I × I)) := ∃ p : Equiv.Perm I,∀ i,(i,p i) ∈ G

/-- **The minimal negative certificates are zero rectangles with side sum one past the order.**
A transcript specifies disjoint finite sets of known ones and known zeroes in a square
matrix. It forces a matching precisely when the known ones contain one, and forces
failure precisely when the zeroes include such a rectangle. For zero-only reports,
every inclusion-minimal negative certificate is a whole rectangle of the stated
size, and removing any one of its entries permits a matching completion.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.2.3, bipartite perfect matching as a permutation, pp. 119–120,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies bipartite matching.
The entry tests are local. Proved here. -/
theorem certificates {I : Type*} [Fintype I] [DecidableEq I] (ones zeros : Finset (I × I))
    (consistent : Disjoint ones zeros) :
    let N := Fintype.card I
    let blocks := fun Z : Finset (I × I) => ∀ G : Finset (I × I),Disjoint G Z → ¬Matches G
    let rect := fun S T : Finset I => S.card+T.card=N+1
    ((∀ G : Finset (I × I),ones ⊆ G → Disjoint G zeros → Matches G) ↔ Matches ones) ∧
    ((∀ G : Finset (I × I),ones ⊆ G → Disjoint G zeros → ¬Matches G) ↔
      ∃ S T : Finset I,rect S T ∧ S ×ˢ T ⊆ zeros) ∧
    ((blocks zeros ∧ ∀ z ∈ zeros,¬blocks (zeros.erase z)) ↔
      ∃ S T : Finset I,rect S T ∧ zeros=S ×ˢ T) := by
  classical
  intro N blocks rect
  have mono {E G : Finset (I × I)} (sub : E ⊆ G) (p : Matches E) : Matches G := by
    obtain ⟨f,h⟩ := p; exact ⟨f,fun i => sub (h i)⟩
  have hall (G : Finset (I × I)) : Matches G ↔ ∀ S : Finset I,
      S.card≤(univ.filter (fun j => ∃ i ∈ S,(i,j) ∈ G)).card := by
    rw [Fintype.all_card_le_filter_rel_iff_exists_injective (fun i j : I => (i,j) ∈ G)]
    constructor
    · rintro ⟨p,h⟩; exact ⟨p,p.injective,h⟩
    · rintro ⟨f,inj,ok⟩; exact ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,ok⟩
  have fail (Z : Finset (I × I)) : ¬Matches Zᶜ ↔ ∃ S T : Finset I,rect S T ∧ S ×ˢ T ⊆ Z := by
    rw [hall]; push Not; constructor
    · rintro ⟨S,small⟩; let K := univ.filter (fun j => ∃ i ∈ S,(i,j) ∈ Zᶜ)
      change K.card<S.card at small
      have sN : S.card≤N := card_le_univ _; have kN : K.card≤N := card_le_univ _
      have space : N+1-S.card≤Kᶜ.card := by rw [card_compl]; omega
      obtain ⟨T,tk,sz⟩ := exists_subset_card_eq space; refine ⟨S,T,by dsimp [rect]; omega,?_⟩
      rintro ⟨i,j⟩ m; obtain ⟨si,tj⟩ := mem_product.mp m; have nk := mem_compl.mp (tk tj)
      by_contra missing; exact nk (mem_filter.mpr ⟨mem_univ _,i,si,mem_compl.mpr missing⟩)
    · rintro ⟨S,T,sz,sub⟩; refine ⟨S,?_⟩; dsimp [rect] at sz
      have le : univ.filter (fun j => ∃ i ∈ S,(i,j) ∈ Zᶜ) ⊆ Tᶜ := by
        intro j jm; obtain ⟨i,im,ij⟩ := (mem_filter.mp jm).2
        exact mem_compl.mpr (fun t => (mem_compl.mp ij) (sub (mem_product.mpr ⟨im,t⟩)))
      have card := card_le_card le; rw [card_compl] at card; have cap := card_le_univ T
      dsimp [N] at sz; omega
  have pct (Z : Finset (I × I)) : blocks Z ↔ ¬Matches Zᶜ := by
    constructor
    · exact fun g => g _ disjoint_compl_left
    · intro bad G dis m
      exact bad (mono (by intro i im; exact mem_compl.mpr (disjoint_left.mp dis im)) m)
  have positive {S T : Finset I} (sz : rect S T) : S.Nonempty ∧ T.Nonempty := by
    dsimp [rect,N] at sz; have a := card_le_univ S; have b := card_le_univ T
    constructor <;> apply card_pos.mp <;> omega
  have rigid {S T U V : Finset I} (d : rect S T) (e : rect U V) (sub : U ×ˢ V ⊆ S ×ˢ T) :
      U ×ˢ V=S ×ˢ T := by
    obtain ⟨⟨u,um⟩,⟨v,vm⟩⟩ := positive e
    have us : U ⊆ S := fun i im =>
      (mem_product.mp (sub (show (i,v) ∈ U ×ˢ V from mem_product.mpr ⟨im,vm⟩))).1
    have vt : V ⊆ T := fun j jm =>
      (mem_product.mp (sub (show (u,j) ∈ U ×ˢ V from mem_product.mpr ⟨um,jm⟩))).2
    have x := card_le_card us; have y := card_le_card vt; dsimp [rect] at d e
    rw [eq_of_subset_of_card_le us (by omega),eq_of_subset_of_card_le vt (by omega)]
  refine ⟨⟨fun h => h _ Subset.rfl consistent,fun h _ sub _ => mono sub h⟩,?_,?_⟩
  · rw [←fail]; constructor
    · exact fun h => h _
        (fun i im => mem_compl.mpr (disjoint_left.mp consistent im)) disjoint_compl_left
    · intro h G _ dis; exact (pct _).2 h G dis
  · constructor
    · rintro ⟨bad,irr⟩; obtain ⟨S,T,sz,sub⟩ := (fail _).1 ((pct _).1 bad)
      refine ⟨S,T,sz,Subset.antisymm ?_ sub⟩; intro z zm; by_contra out
      apply irr z zm; apply (pct _).2; apply (fail _).2; refine ⟨S,T,sz,?_⟩
      intro i im; exact mem_erase.mpr ⟨fun e => out (e ▸ im),sub im⟩
    · rintro ⟨S,T,sz,rfl⟩; refine ⟨(pct _).2 ((fail _).2 ⟨S,T,sz,Subset.rfl⟩),?_⟩
      intro z zm bad; obtain ⟨U,V,uv,sub⟩ := (fail _).1 ((pct _).1 bad)
      have e := rigid sz uv (sub.trans (erase_subset ..)); exact (notMem_erase z _) (sub (e ▸ zm))

end HallQueries
