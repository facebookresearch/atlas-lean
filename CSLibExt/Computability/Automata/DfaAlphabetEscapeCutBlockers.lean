/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Global alphabet failures in deterministic state machines -/

@[expose] public section
namespace LetterBarrier
open Finset

/-- **The escape alphabet of a state set consists of letters that leave it from some member.**
A forbidden letter is disabled everywhere, not just at one transition.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic transitions. Defined here. -/
def escape {Q A : Type*} [Fintype A] [DecidableEq Q] (M : DFA A Q) (S : Finset Q) :=
  univ.filter (fun a => ∃ p ∈ S,M.step p a ∉ S)

/-- **A closed alphabet blocker leaves no accepted word using only enabled letters.**
A word avoids the forbidden set only if every one of its positions avoids it.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
acceptance from a start state. Defined here. -/
def Blocks {Q A : Type*} (M : DFA A Q) (B : Finset A) :=
  ∀ w : List A,(∀ a ∈ w,a ∉ B) → w ∉ M.accepts

/-- **Minimal global alphabet blockers are the minimal escape alphabets of separating cuts.**
A cut contains the initial state and no accepting state. Disabling a set of letters
kills the entire accepted language exactly when that set contains the escape alphabet
of a cut. For a minimal blocker, the cut of enabled reachable states has exactly those
escape letters. Restoring any one of them admits a word whose only forbidden letter
is that restored letter, possibly used repeatedly. This includes empty languages and
machines accepting the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic runs and acceptance, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word runs. The global blocking criterion is local. Proved here. -/
theorem cuts {Q A : Type*} [Finite Q] [Fintype A] [DecidableEq Q] [DecidableEq A]
    (M : DFA A Q) (B : Finset A) :
    let cut := fun S : Finset Q => M.start ∈ S ∧ ∀ p ∈ S,p ∉ M.accept
    let reachable := fun D : Finset A => {p : Q | ∃ w : List A,(∀ a ∈ w,a ∉ D) ∧ M.eval w=p}
    (Blocks M B ↔ ∃ S,cut S ∧ escape M S ⊆ B) ∧
    ((Blocks M B ∧ ∀ C ⊂ B,¬Blocks M C) ↔ ∃ S,cut S ∧ (S : Set Q)=reachable B ∧ escape M S=B ∧
      ∀ a ∈ B,∃ w ∈ M.accepts,w.toFinset ∩ B={a}) := by
  classical
  let _ := Fintype.ofFinite Q
  intro cut reachable
  have em (S a) : a ∈ escape M S ↔ ∃ p ∈ S,M.step p a ∉ S := by simp [escape]
  have fromCut {D S} (good : cut S) (sub : escape M S ⊆ D) : Blocks M D := by
    intro w avoids; apply good.2
    change M.eval w ∈ S
    induction w using List.reverseRecOn with
    | nil => exact good.1
    | append_singleton v a ih =>
      have prev := ih (fun x xm => avoids x (by simp [xm])); rw [DFA.eval_append_singleton]
      by_contra no; exact avoids a (by simp) (sub ((em _ _).2 ⟨_,prev,no⟩))
  have outside {D} (block : Blocks M D) : ∃ S,cut S ∧ (S : Set Q)=reachable D ∧ escape M S ⊆ D := by
    let S := univ.filter (fun p => p ∈ reachable D)
    have sm (p) : p ∈ S ↔ p ∈ reachable D := by simp [S]
    refine ⟨S,⟨(sm _).2 ⟨[],by simp,rfl⟩,?_⟩,by ext; apply sm,?_⟩
    · intro p pm; obtain ⟨w,a,rfl⟩ := (sm _).1 pm; exact block w a
    · intro a ae; obtain ⟨p,pm,leave⟩ := (em _ _).1 ae; by_contra no
      obtain ⟨w,aw,rfl⟩ := (sm _).1 pm; apply leave; apply (sm _).2
      refine ⟨w++[a],?_,DFA.eval_append_singleton ..⟩; intro x xm
      simp only [List.mem_append,List.mem_singleton] at xm
      rcases xm with h|rfl
      · exact aw x h
      · exact no
  refine ⟨⟨fun h => by obtain ⟨S,c,_,s⟩ := outside h; exact ⟨S,c,s⟩,
    fun ⟨_,c,sub⟩ => fromCut c sub⟩,?_⟩; constructor
  · rintro ⟨h,minimal⟩; obtain ⟨S,c,e,sub⟩ := outside h
    have eq : escape M S=B := by
      by_contra ne
      exact minimal _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) (fromCut c Subset.rfl)
    refine ⟨S,c,e,eq,?_⟩; intro a am; have witness := minimal _ (erase_ssubset am)
    unfold Blocks at witness; push Not at witness; obtain ⟨w,avoid,accept⟩ := witness
    have used : a ∈ w := by
      by_contra no; exact h w (fun x xm bm => avoid _ xm (mem_erase.mpr ⟨by grind,bm⟩)) accept
    refine ⟨w,accept,?_⟩; ext x; simp only [mem_inter,List.mem_toFinset,mem_singleton]
    constructor; · rintro ⟨xm,bm⟩; by_contra ne; exact avoid _ xm (mem_erase.mpr ⟨ne,bm⟩)
    rintro rfl; exact ⟨used,am⟩
  · rintro ⟨S,c,_,eq,privateHit⟩; refine ⟨fromCut c eq.subset,?_⟩; intro T sub h
    obtain ⟨a,am,nt⟩ := exists_of_ssubset sub; obtain ⟨w,accept,e⟩ := privateHit a am
    apply h w _ accept; intro x xm xt
    have m := mem_inter.mpr ⟨List.mem_toFinset.mpr xm,sub.subset xt⟩
    have same : x=a := mem_singleton.mp (e ▸ m); exact nt (same ▸ xt)

end LetterBarrier
