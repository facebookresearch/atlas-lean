/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # A periodic certificate of ambiguity at a displaced codeword boundary -/

@[expose] public section
namespace BlockPhase

/-- **A displaced window consists of one block's suffix and the next block's prefix.**
The offset and the output position are both measured from zero inside one block.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The boundary splice is local. Defined here. -/
def splice {w : Nat} {A : Type*} (d : Fin w) (x y : Fin w → A) (i : Fin w) :=
  if h : d.val+i.val<w then x ⟨d.val+i.val,h⟩ else y ⟨d.val+i.val-w,by omega⟩

/-- **A long ambiguity at one phase already has a periodic witness of bounded block period.**
Fix a finite codebook of equal-width words and an offset inside a word. Read one
shifted window across every adjacent pair. If all those windows remain legal for
as many pairs as there are blocks in the codebook, they can remain legal forever.
A repeating stream then suffices, with a positive period no larger than the size of
the codebook. This tests unknown alignment rather than decoding from a known cut.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, word indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
finite words and substrings. The bounded periodic witness is local. Proved here. -/
theorem pumping {w : Nat} {A : Type*} (C : Finset (Fin w → A)) (d : Fin w) :
    let good := fun (f : Nat → ↥C) i => splice d (f i).val (f (i+1)).val ∈ C
    let run := fun k => ∃ f,∀ i<k,good f i
    (run C.card ↔ ∃ p,0<p ∧ p≤C.card ∧ ∃ f,(∀ i,f (i+p)=f i) ∧ ∀ i,good f i) ∧
      (run C.card ↔ ∀ k,run k) := by
  classical
  intro good run
  have make (has : run C.card) : ∃ p,0<p ∧ p≤C.card ∧ ∃ f,(∀ i,f (i+p)=f i) ∧ ∀ i,good f i := by
    obtain ⟨f,ok⟩ := has
    obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (C.card+1) => f i.val) (by simp)
    have pump (a b : Nat) (ab : a<b) (bound : b≤C.card) (eq : f a=f b) :
        ∃ p,0<p ∧ p≤C.card ∧ ∃ g,(∀ i,g (i+p)=g i) ∧ ∀ i,good g i := by
      let p := b-a; have hp : 0<p := by dsimp [p]; omega
      have total : a+p=b := by dsimp [p]; omega
      let g := fun i => f (a+i%p)
      refine ⟨p,hp,by dsimp [p]; omega,g,by simp [g],?_⟩
      intro i; have z := Nat.mod_lt i hp
      have edge := ok (a+i%p) (by omega)
      change splice d (f (a+i%p)).val (f (a+(i+1)%p)).val ∈ C
      change splice d (f (a+i%p)).val (f (a+i%p+1)).val ∈ C at edge
      rw [←Nat.mod_add_mod i p 1]; by_cases wrap : i%p+1=p
      · rw [wrap,Nat.mod_self,Nat.add_zero,eq]
        have sum : a+i%p+1=b := by omega
        rwa [sum] at edge
      · rw [Nat.mod_eq_of_lt (show i%p+1<p by omega),←Nat.add_assoc]; exact edge
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact pump i j lt (by omega) same
    · exact pump j i gt (by omega) same.symm
  refine ⟨⟨make,fun ⟨_,_,_,f,_,ok⟩ => ⟨f,fun i _ => ok i⟩⟩,?_,fun h => h _⟩
  intro h k; obtain ⟨_,_,_,f,_,ok⟩ := make h; exact ⟨f,fun i _ => ok i⟩

end BlockPhase
