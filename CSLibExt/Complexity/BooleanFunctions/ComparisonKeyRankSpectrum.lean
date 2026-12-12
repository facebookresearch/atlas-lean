/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # All possible ranks of one key after strict comparisons -/

@[expose] public section
namespace RankSpectrum
open Finset Relation

/-- **A compatible scoring assigns distinct scores and respects each recorded comparison.**
Only the relative ordering of scores is observed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the binary
observation model. Defined here. -/
def Fits {n : Nat} (R : Fin n → Fin n → Prop) (f : Fin n → Nat) :=
  Function.Injective f ∧ ∀ a b,R a b → f a<f b

/-- **The possible ranks form the whole interval between the forced comparison bounds.**
Label the keys in any one order consistent with the observations, and fix a target.
A proposed set of lower keys occurs exactly when it contains all forced predecessors,
contains neither the target nor a forced successor, and is closed under observed
predecessors. Every cardinality between those of the smallest and largest such sets
is possible. Ranks count the number strictly below the target, starting at zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary decisions. The
comparison rank characterization is local. Proved here. -/
theorem ranks {n : Nat} (R : Fin n → Fin n → Prop) (truth : ∀ a b, R a b → a < b) (t : Fin n) :
    letI := Classical.propDecidable
    let L := univ.filter (fun a => TransGen R a t)
    let U := univ.filter (fun a => a≠t ∧ ¬TransGen R t a)
    let down := fun S : Finset (Fin n) => ∀ a b,R a b → b ∈ S → a ∈ S
    let before := fun f : Fin n → Nat => univ.filter (fun a => f a<f t)
    (∀ S,(∃ f,Fits R f ∧ before f=S) ↔ L ⊆ S ∧ S ⊆ U ∧ down S) ∧
      ∀ k,(∃ f,Fits R f ∧ (before f).card=k) ↔ L.card≤k ∧ k≤U.card := by
  classical
  intro L U down before
  have trans {f : Fin n → Nat} (h : ∀ a b,R a b → f a<f b) {a b} (p : TransGen R a b) :
      f a<f b := by
    induction p with | single e => exact h _ _ e | tail _ e ih => exact ih.trans (h _ _ e)
  have lmem (a) : a ∈ L ↔ TransGen R a t := by simp [L]
  have umem (a) : a ∈ U ↔ a≠t ∧ ¬TransGen R t a := by simp [U]
  have lu : L ⊆ U := by
    intro a m; have at' : a<t := trans (f:=Fin.val) truth ((lmem _).1 m)
    exact (umem _).2 ⟨ne_of_lt at',fun g => (not_lt_of_gt at') (trans (f:=Fin.val) truth g)⟩
  have ld : down L := by
    intro a b e bm; exact (lmem _).2 (((lmem _).1 bm).head e)
  have ud : down U := by
    intro a b e bm; obtain ⟨_,no⟩ := (umem _).1 bm; apply (umem _).2
    exact ⟨fun eq => no (eq ▸ TransGen.single e),fun tr => no (tr.tail e)⟩
  have sets (S) : (∃ f,Fits R f ∧ before f=S) ↔ L ⊆ S ∧ S ⊆ U ∧ down S := by
    constructor
    · rintro ⟨f,⟨_,h⟩,rfl⟩; have m (a) : a ∈ before f ↔ f a<f t := by simp [before]
      refine ⟨fun a ma => (m _).2 (trans h ((lmem _).1 ma)),?_,?_⟩
      · intro a ma; apply (umem _).2; have z := (m _).1 ma
        refine ⟨fun eq => by subst a; omega,fun path => ?_⟩; have := trans h path; omega
      · intro a b e bm; exact (m _).2 ((h _ _ e).trans ((m _).1 bm))
    · rintro ⟨ls,su,d⟩; let f (a : Fin n) := if a ∈ S then a.val else if a=t then n else n+1+a.val
      have notT : t ∉ S := fun m => ((umem t).1 (su m)).1 rfl
      have ft : f t=n := by simp [f,notT]
      refine ⟨f,⟨?_,?_⟩,?_⟩
      · intro a b eq; have := a.isLt; have := b.isLt; dsimp [f] at eq
        split_ifs at eq <;> exact Fin.ext (by omega)
      · intro a b e; have lt := truth a b; have al := a.isLt; have bl := b.isLt
        have toT (eq : b=t) : a ∈ S := ls ((lmem _).2 (eq ▸ TransGen.single e))
        dsimp [f]; split_ifs <;> grind
      · ext a; rw [show a ∈ before f ↔ f a<f t by simp [before],ft]
        by_cases h : a ∈ S
        · simp [f,h,a.isLt]
        · simp [f,h]; split_ifs <;> omega
  have fill (d) (le : L.card+d≤U.card) : ∃ S,L ⊆ S ∧ S ⊆ U ∧ down S ∧ S.card=L.card+d := by
    induction d with
    | zero => exact ⟨L,Subset.rfl,lu,ld,by simp⟩
    | succ d ih =>
      obtain ⟨S,ls,su,ds,sz⟩ := ih (by omega); have lt : S.card<U.card := by omega
      have ne : (U \ S).Nonempty := by
        apply sdiff_nonempty.mpr; intro sub; have := card_le_card sub; omega
      let a := (U \ S).min' ne; obtain ⟨au,an⟩ := mem_sdiff.mp (min'_mem _ ne)
      refine ⟨insert a S,ls.trans (subset_insert ..),insert_subset au su,?_,by
        rw [card_insert_of_notMem an,sz]; omega⟩
      intro b c bc cm; rcases mem_insert.mp cm with rfl|cm
      · apply mem_insert_of_mem; by_contra no; have bm := ud b a bc au
        have low : a≤b := min'_le _ _ (mem_sdiff.mpr ⟨bm,no⟩)
        exact (not_lt_of_ge low) (truth _ _ bc)
      · exact mem_insert_of_mem (ds b c bc cm)
  refine ⟨sets,?_⟩; intro k; constructor
  · rintro ⟨f,h,rfl⟩; obtain ⟨ls,su,_⟩ := (sets _).1 ⟨f,h,rfl⟩
    exact ⟨card_le_card ls,card_le_card su⟩
  · rintro ⟨lo,hi⟩; obtain ⟨S,ls,su,ds,sz⟩ := fill (k-L.card) (by omega)
    obtain ⟨f,h,e⟩ := (sets S).2 ⟨ls,su,ds⟩; exact ⟨f,h,by rw [e,sz]; omega⟩

end RankSpectrum
