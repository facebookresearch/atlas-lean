/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Minimum-rank input words and incompressible state sets -/

@[expose] public section
namespace RankImage
open Finset

/-- **Reading the same word from a whole set gives its simultaneous endpoint image.**
All states are potential starts. Neither the designated start nor the final labels
restrict this image.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies deterministic runs. The simultaneous image is local. Defined here. -/
def image {A Q : Type*} [DecidableEq Q] (M : DFA A Q) (S : Finset Q) (w : List A) :=
  S.image (fun q => M.evalFrom q w)

/-- **A state set is incompressible if no common continuation coalesces distinct members.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
deterministic transitions. The state-set test is local. Defined here. -/
def Apart {A Q : Type*} (M : DFA A Q) (S : Finset Q) :=
  ∀ w : List A,Set.InjOn (fun q => M.evalFrom q w) ↑S

/-- **Minimum word rank equals maximum incompressible cardinality, attained by an endpoint image.**
A word is rank-minimizing exactly when its entire image is incompressible. Every
minimum-rank word maps every maximum incompressible set onto its entire image,
without identifying any two members there. A suffix that cannot further compress
the given image is tested against all words, not just individual letters.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic runs. The minimax identity and image criterion are local. Proved here. -/
theorem duality {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) :
    let all' := fun w => image M univ w; let rank := fun w => (all' w).card
    ∃ r,IsLeast (Set.range rank) r ∧ IsGreatest {n | ∃ S,Apart M S ∧ S.card=n} r ∧
      (∀ w,rank w=r ↔ Apart M (all' w)) ∧
      ∀ S,Apart M S → S.card=r → ∀ w,rank w=r → image M S w=all' w := by
  classical
  intro all' rank
  have cat (p : Q) (u v : List A) : M.evalFrom p (u++v)=M.evalFrom (M.evalFrom p u) v := by
    induction u generalizing p with | nil => rfl | cons a u ih => exact ih _
  have compose (u v) : image M (all' u) v=all' (u++v) := by
    simp [image,all',image_image,cat,Function.comp_def]
  let ranks := (range (Fintype.card Q+1)).filter (fun k => ∃ w,rank w=k)
  have member (w) : rank w ∈ ranks := by
    have h : rank w ≤ Fintype.card Q := card_le_univ _
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨w,rfl⟩⟩
  let r := ranks.min' ⟨_,member []⟩; obtain ⟨u,ru⟩ := (mem_filter.mp (min'_mem ranks _)).2
  have least (w) : r ≤ rank w := min'_le ranks _ (member w)
  have included (S : Finset Q) w : image M S w ⊆ all' w := image_subset_image (subset_univ _)
  have cap {S} (h : Apart M S) : S.card ≤ r := by
    have bound := card_le_card (included S u)
    change (image M S u).card ≤ rank u at bound
    rwa [show (image M S u).card=S.card from card_image_of_injOn (h u),ru] at bound
  have criterion (w) : rank w=r ↔ Apart M (all' w) := by
    constructor
    · intro eq v; apply card_image_iff.mp
      change (image M (all' w) v).card=(all' w).card; apply le_antisymm card_image_le
      change rank w ≤ (image M (all' w) v).card
      rw [compose,eq]; exact least _
    · intro h; exact le_antisymm (cap h) (least w)
  refine ⟨r,⟨⟨u,ru⟩,fun _ ⟨w,e⟩ => e ▸ least w⟩,?_,criterion,?_⟩
  · exact ⟨⟨all' u,(criterion u).1 ru,ru⟩,fun _ ⟨S,h,e⟩ => e ▸ cap h⟩
  · intro S ok sz w eq; apply eq_of_subset_of_card_le (included S w)
    rw [show (image M S w).card=S.card from card_image_of_injOn (ok w),sz]; exact eq.le

end RankImage
