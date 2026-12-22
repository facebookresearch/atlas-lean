/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Robust teaching of one monotone Boolean function -/

@[expose] public section
namespace BoundaryTeach
open Finset

/-- **A boundary point is a minimal true input or a maximal false input.**
Strict predecessors of the former are false; strict successors of the latter are true.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, monotone Boolean functions, p. 242,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines monotone Boolean
functions on the cube. Defined here. -/
def Boundary {I : Type*} [PartialOrder I] (f : I → Bool) (i : I) :=
  (f i=true ∧ ∀ j,j < i → f j=false) ∨ (f i=false ∧ ∀ j,i<j → f j=true)

/-- **The disagreement count charges each sampled clock separately.**
Different clocks can query the same input. The order of the clocks does not affect this
count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, monotone Boolean functions, p. 242,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies Boolean verdicts.
Defined here. -/
def errors {J : Type*} [Fintype J] (a b : J → Bool) := (univ.filter (fun j => a j≠b j)).card

/-- **The nearest competing monotone table is a one-point boundary change.**
On a finite nonempty poset, the smallest disagreement count among other monotone tables
equals the least number of clocks at any boundary point. With at most $e$ corrupted
answers, the possible reports of the specified table are disjoint from those of every
rival exactly when each boundary is observed at least $2e+1$ times. The sample may miss
points and may repeat an input. No monotonicity is imposed on a corrupted report.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §13.3, Definition 13.7, monotone Boolean functions, p. 242,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines Boolean monotonicity.
Proved here. -/
theorem teach {I J : Type*} [PartialOrder I] [Finite I] [Nonempty I] [DecidableEq I]
    [Fintype J] (f : I → Bool) (mono : Monotone f) (sample : J → I) (e : Nat) :
    let weight := fun i => (univ.filter (fun j => sample j=i)).card
    let rival := fun g : I → Bool => Monotone g ∧ g≠f
    (∃ i,Boundary f i ∧ IsLeast {d | ∃ g,rival g ∧ errors (f ∘ sample) (g ∘ sample)=d} (weight i)) ∧
    ((∀ g,rival g → ∀ y,errors (f ∘ sample) y≤e → e<errors (g ∘ sample) y) ↔
      ∀ i,Boundary f i → 2*e<weight i) := by
  classical
  let _ := Fintype.ofFinite I
  intro weight rival
  have hit (g : I → Bool) (gm : Monotone g) (ne : g≠f) : ∃ i,Boundary f i ∧ g i≠f i := by
    obtain ⟨x,diff⟩ := Function.ne_iff.mp ne; cases fx : f x with
    | true =>
      let S := univ.filter (fun a => a≤x ∧ f a=true); have m : x ∈ S := by simp [S,fx]
      obtain ⟨a,am,minimal⟩ := exists_minimalFor id S ⟨x,m⟩
      obtain ⟨ax,fa⟩ := (mem_filter.mp am).2; have ga := gm ax
      refine ⟨a,Or.inl ⟨fa,?_⟩,by cases h : g a <;> cases j : g x <;> simp_all [Bool.le_iff_imp]⟩
      intro j ja; by_contra! jt
      have jm : j ∈ S := mem_filter.mpr ⟨mem_univ _,ja.le.trans ax,by simpa using jt⟩
      exact ja.not_ge (minimal jm ja.le)
    | false =>
      let S := univ.filter (fun a => x≤a ∧ f a=false); have m : x ∈ S := by simp [S,fx]
      obtain ⟨a,am,maximal⟩ := exists_maximalFor id S ⟨x,m⟩
      obtain ⟨xa,fa⟩ := (mem_filter.mp am).2; have ga := gm xa
      refine ⟨a,Or.inr ⟨fa,?_⟩,by cases h : g a <;> cases j : g x <;> simp_all [Bool.le_iff_imp]⟩
      intro j aj; by_contra! jf
      have jm : j ∈ S := mem_filter.mpr ⟨mem_univ _,xa.trans aj.le,by simpa using jf⟩
      exact aj.not_ge (maximal jm aj.le)
  have flip (i) (h : Boundary f i) : ∃ g,rival g ∧ errors (f ∘ sample) (g ∘ sample)=weight i := by
    let g := Function.update f i (!f i); have ne : g≠f := by
      intro eq; have same := congrFun eq i; simp [g] at same
    refine ⟨g,⟨?_,ne⟩,?_⟩
    · intro a b ab; by_cases ai : a=i
      · subst a; by_cases bi : b=i; · subst b; rfl
        have lt : i<b := lt_of_le_of_ne ab (Ne.symm bi)
        rcases h with ⟨v,_⟩|⟨v,k⟩
        · simp [g,bi,v]
        · simp [g,bi,v,k b lt]
      · by_cases bi : b=i
        · subst b; have lt : a < i := lt_of_le_of_ne ab ai
          rcases h with ⟨v,k⟩|⟨v,_⟩
          · simp [g,ai,v,k a lt]
          · simp [g,ai,v]
        · simpa [g,ai,bi] using mono ab
    · unfold errors; apply congrArg Finset.card; ext j
      simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
      by_cases eq : sample j=i <;> simp [g,eq]
  have bound (g) (rg : rival g) : ∃ i,Boundary f i ∧ weight i≤errors (f ∘ sample) (g ∘ sample) := by
    obtain ⟨i,bd,dis⟩ := hit g rg.1 rg.2; refine ⟨i,bd,card_le_card ?_⟩
    intro j m; have eq := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa [eq] using Ne.symm dis⟩
  have any : ∃ i,Boundary f i := by
    let x := Classical.arbitrary I; let g : I → Bool := fun _ => !f x
    have r := hit g monotone_const (by intro eq; have h := congrFun eq x; simp [g] at h)
    exact ⟨_,r.choose_spec.1⟩
  let D := univ.filter (Boundary f); obtain ⟨i,im,low⟩ := exists_min_image D weight
    (by obtain ⟨i,ib⟩ := any; exact ⟨i,by simp [D,ib]⟩)
  have bd := (mem_filter.mp im).2; obtain ⟨g,rg,eq⟩ := flip i bd
  have balls (a b : J → Bool) : (∃ y,errors a y≤e ∧ errors b y≤e) ↔ errors a b≤2*e := by
    let S := univ.filter (fun j => a j≠b j)
    constructor
    · rintro ⟨y,h,k⟩
      have sub : S ⊆ (univ.filter (fun j => a j≠y j)) ∪
          univ.filter (fun j => b j≠y j) := by
        intro j m; simp [S] at m; simp; grind
      have c := (card_le_card sub).trans (card_union_le ..)
      change errors a b≤errors a y+errors b y at c; omega
    · intro cap; obtain ⟨T,sub,size⟩ := exists_subset_card_eq (s:=S) (Nat.min_le_left S.card e)
      let y (j) := if j ∈ T then b j else a j
      have difA : univ.filter (fun j => a j≠y j)=T := by
        ext j; by_cases h : j ∈ T
        · have dis := (mem_filter.mp (sub h)).2; simp [y,h,dis]
        · simp [y,h]
      have difB : univ.filter (fun j => b j≠y j)=S \ T := by
        ext j; by_cases h : j ∈ T <;> simp [y,S,h,ne_comm]
      refine ⟨y,?_,?_⟩
      · change _root_.Finset.card _≤e; rw [difA,size]; omega
      · change _root_.Finset.card _≤e; rw [difB,card_sdiff_of_subset sub,size]
        change S.card≤2*e at cap; omega
  refine ⟨⟨i,bd,⟨g,rg,eq⟩,?_⟩,?_⟩
  · rintro d ⟨u,ur,rfl⟩; obtain ⟨j,jb,c⟩ := bound u ur; exact (low _ (by simp [D,jb])).trans c
  · constructor
    · intro robust j jb; obtain ⟨u,ur,dist⟩ := flip j jb; by_contra! small
      obtain ⟨y,l,r⟩ := (balls _ _).2 (dist ▸ small); exact (not_lt.mpr r) (robust u ur y l)
    · intro all u ur y l; by_contra! r; obtain ⟨j,jb,c⟩ := bound u ur
      have near := (balls _ _).1 ⟨y,l,r⟩; have := all j jb; omega

end BoundaryTeach
