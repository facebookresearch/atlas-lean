/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-! # Minimum fresh-marker erasures for forbidden substrings -/

@[expose] public section
namespace PatternErase
open Finset

/-- **The occurrence family records the inclusive endpoints of nonempty dictionary matches.**
A pair is present when some forbidden word matches at that start and has that last index.
Coincident intervals need not be distinguished when hitting them.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
contiguous substrings. Defined here. -/
def windows {A : Type*} [DecidableEq A] (w : List A) (D : Finset (List A)) :=
  ((range w.length) ×ˢ D).filter (fun (i, p) => p ≠ [] ∧ i + p.length ≤ w.length ∧
    ∀ j : Fin p.length,w[i+j.val]?=some p[j]) |>.image (fun (i,p) => (i,i+p.length-1))

/-- **A hit set marks at least one address in each listed closed interval.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes positions in a word. Defined here. -/
def Hits (F : Finset (Nat × Nat)) (H : Finset Nat) := ∀ u ∈ F,∃ h ∈ H,u.1≤h ∧ h≤u.2

/-- **A packing contains only mutually disjoint closed occurrence intervals.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the interval interpretation of substrings. Defined here. -/
def Apart (P : Finset (Nat × Nat)) := ∀ u ∈ P,∀ v ∈ P,u≠v → u.2<v.1 ∨ v.2<u.1

/-- **A specified original match survives precisely when its whole interval is unmarked.**
Fresh markers are outside the original alphabet. In particular marking a position never
creates a new match for an original-alphabet pattern.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes contiguous matches. Proved here. -/
theorem survival {A : Type*} (w p : List A) (i : Nat) (H : Finset Nat) :
    (∀ j : Fin p.length,(if i+j.val ∈ H then none else w[i+j.val]?)=some p[j]) ↔
      (∀ j : Fin p.length,w[i+j.val]?=some p[j]) ∧ ∀ h ∈ H,¬(i ≤ h ∧ h < i + p.length) := by
  constructor
  · intro ok; have both (j : Fin p.length) : i+j.val ∉ H ∧ w[i+j.val]?=some p[j] := by
      have val := ok j; split at val <;> simp_all
    refine ⟨fun j => (both j).2,?_⟩; rintro h hm ⟨lo,hi⟩
    let j : Fin p.length := ⟨h-i,by omega⟩
    exact (both j).1 (by rwa [show i+j.val=h by dsimp [j]; omega])
  · rintro ⟨ok,clear⟩ j; have jm := j.isLt
    have no : i+j.val ∉ H := fun mem => clear _ mem ⟨by omega,by omega⟩
    simp [no,ok]

/-- **The fewest fresh markers needed equals the greatest number of disjoint forbidden windows.**
At the chosen positions the old letter becomes an outside symbol, represented by `none`.
An original occurrence survives exactly when none of its addresses is marked. There is
an actual hitting set of in-range positions and an actual packing witnessing equal costs.
The empty family needs no marks. The result concerns nonempty forbidden words only.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
substrings as contiguous segments. Proved here. -/
theorem optimum {A : Type*} [DecidableEq A] (w : List A) (D : Finset (List A)) :
    let F := windows w D
    (∀ H : Finset Nat,Hits F H ↔ ∀ p ∈ D,p≠[] → ∀ i,i+p.length≤w.length →
      ¬∀ j : Fin p.length,(if i+j.val ∈ H then none else w[i+j.val]?)=some p[j]) ∧
    ∃ H ⊆ range w.length,∃ P ⊆ F,Hits F H ∧ Apart P ∧ H.card=P.card ∧
      (∀ K,Hits F K → H.card≤K.card) ∧ (∀ Q ⊆ F,Apart Q → Q.card≤P.card) := by
  classical
  intro F
  have eligible {u : Nat × Nat} (mem : u ∈ F) : u.1≤u.2 ∧ u.2<w.length := by
    obtain ⟨⟨i,p⟩,m,rfl⟩ := mem_image.mp mem; obtain ⟨_,ne,bound,_⟩ := mem_filter.mp m
    have pos := List.length_pos_iff.mpr ne; dsimp at *; omega
  constructor
  · intro H; constructor
    · intro hit p pd pn i bound ok; have len := List.length_pos_iff.mpr pn
      have clean (j : Fin p.length) : i+j.val ∉ H ∧ w[i+j.val]?=some p[j] := by
        have h := ok j; split at h <;> simp_all
      have m : (i,i+p.length-1) ∈ F := mem_image.mpr ⟨(i,p),mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega),pd⟩,pn,bound,fun j => (clean j).2⟩,rfl⟩
      obtain ⟨x,xH,lo,hi⟩ := hit _ m; let j : Fin p.length := ⟨x-i,by dsimp at hi lo; omega⟩
      have eq : i+j.val=x := by dsimp [j]; dsimp at lo; omega
      exact (clean j).1 (eq ▸ xH)
    · intro gone u um; by_contra! no
      obtain ⟨⟨i,p⟩,m,rfl⟩ := mem_image.mp um
      obtain ⟨pair,pn,bound,ok⟩ := mem_filter.mp m
      apply gone p (mem_product.mp pair).2 pn i bound; intro j
      have nz : i+j.val ∉ H := by intro h; have bad := no _ h; dsimp at bad; have := j.isLt; omega
      simp [nz,ok j]
  · have dual {P G : Finset (Nat × Nat)} (sub : P ⊆ G) (apart : Apart P) {H} (hit : Hits G H) :
        P.card≤H.card := by
      choose f inH good using fun u (m : u ∈ P) => hit u (sub m)
      have inj : Function.Injective (fun u : P => f u u.property) := by
        intro a b e; by_contra ne; have diff : a.val≠b.val := fun x => ne (Subtype.ext x)
        have cut := apart _ a.property _ b.property diff; have := good a a.property
        have := good b b.property; change f a a.property=f b b.property at e; omega
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
        (fun u : P => (⟨f u u.property,inH u u.property⟩ : H))
        (fun _ _ e => inj (congrArg Subtype.val e))
    have build (G : Finset (Nat × Nat)) (sub : G ⊆ F) : ∃ H ⊆ range w.length,∃ P ⊆ G,
        Hits G H ∧ Apart P ∧ H.card=P.card := by
      induction G using Finset.strongInductionOn with
      | _ G ih =>
        by_cases nil : G=∅
        · subst G; exact ⟨∅,empty_subset _,∅,Subset.rfl,by simp [Hits],by simp [Apart],rfl⟩
        · obtain ⟨u,um,least⟩ := exists_min_image G Prod.snd (nonempty_iff_ne_empty.mpr nil)
          let R := G.filter (fun v => u.2<v.1)
          have Rsub : R ⊆ G := filter_subset ..
          have un : u ∉ R := fun h => (Nat.not_lt_of_ge (eligible (sub um)).1) (mem_filter.mp h).2
          have lt : R ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨Rsub,fun eq => un (eq ▸ um)⟩
          obtain ⟨H,rangeH,P,subP,hit,apart,sz⟩ := ih R lt (Rsub.trans sub)
          let K := insert u.2 (H.filter (fun x => u.2<x))
          have good : Hits G K := by
            intro v vm; by_cases after : u.2<v.1
            · obtain ⟨x,xH,lo,hi⟩ := hit v (mem_filter.mpr ⟨vm,after⟩)
              exact ⟨x,mem_insert_of_mem (mem_filter.mpr ⟨xH,by omega⟩),lo,hi⟩
            · exact ⟨u.2,mem_insert_self ..,by omega,least _ vm⟩
          have extP : insert u P ⊆ G := insert_subset um (subP.trans Rsub)
          have ap : Apart (insert u P) := by
            intro a am b bm ne; rcases mem_insert.mp am with au|am
            · subst a; rcases mem_insert.mp bm with bu|bm
              · exact (ne bu.symm).elim
              · left; exact (mem_filter.mp (subP bm)).2
            · rcases mem_insert.mp bm with bu|bm
              · subst b; right; exact (mem_filter.mp (subP am)).2
              · exact apart _ am _ bm ne
          have lo := dual extP ap good
          have up : K.card≤H.card+1 := (card_insert_le ..).trans
            (by have := card_le_card (filter_subset (fun x => u.2<x) H); omega)
          have pe : (insert u P).card=P.card+1 := card_insert_of_notMem (fun h => un (subP h))
          exact ⟨K,insert_subset (mem_range.mpr (eligible (sub um)).2)
            ((filter_subset ..).trans rangeH),insert u P,extP,good,ap,by omega⟩
    obtain ⟨H,hH,P,hP,hit,apart,sz⟩ := build F Subset.rfl
    exact ⟨H,hH,P,hP,hit,apart,sz,fun K hk => sz ▸ dual hP apart hk,
      fun Q qs qa => sz ▸ dual qs qa hit⟩

end PatternErase
