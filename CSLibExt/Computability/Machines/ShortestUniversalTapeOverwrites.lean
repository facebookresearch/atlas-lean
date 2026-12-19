/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Universal equivalence and shortest Boolean tape overwrite logs -/

@[expose] public section
namespace WriteBasis

/-- **The last writer to a queried cell determines its final symbol, if any.**
Each list entry is an addressed write to a Boolean tape. The addresses and write values
are fixed independently of the initial tape; there are no intervening observations.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes overwriting a tape symbol. Defined here. -/
def last {I : Type*} [DecidableEq I] : List (I × Bool) → I → Option Bool
  | [],_ => none | (i,b)::s,j => (last s j).or (if i=j then some b else none)

/-- **The shortened log retains just the final write to every touched address.**
Survivors occur in their original order. Dropping dead writes preserves final tape values,
not any intermediate read or the time and movement of a particular tape head.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies tape updates. Defined here. -/
def keep {I : Type*} [DecidableEq I] : List (I × Bool) → List (I × Bool)
  | [] => [] | (i,b)::s => if (last s i).isSome then keep s else (i,b)::keep s

/-- **Two fixed write scripts are equivalent if every initial tape has the same final contents.**
An address not written by a script retains its initial value. No restrictions on the
address set, on possible initial bits, or on address order are imposed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
final cell semantics. Defined here. -/
def Same {I : Type*} [DecidableEq I] (s t : List (I × Bool)) :=
  ∀ (init : I → Bool) i, (last s i).getD (init i)=(last t i).getD (init i)

/-- **Among universally equivalent overwrite logs, the shortest are permutations of the survivors.**
The retained log is a subsequence of the original and is itself universally equivalent.
Every equivalent script has at least that many writes. For an equivalent script equality
of lengths holds exactly when it is a permutation of the retained writes. A replacement
script is not required to be a subsequence of the given one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
cell overwrites. Proved here. -/
theorem shortest {I : Type*} [DecidableEq I] (s : List (I × Bool)) :
    (keep s).Sublist s ∧ Same (keep s) s ∧ (∀ t, t.Perm (keep s) → Same t s) ∧
    ∀ t, Same t s →
      (keep s).length≤t.length ∧ (t.length=(keep s).length ↔ t.Perm (keep s)) := by
  have char (v w : List (I × Bool)) : Same v w ↔ ∀ i,last v i=last w i := by
    constructor
    · intro h i; have a := h (fun _ => true) i; have b := h (fun _ => false) i
      cases e : last v i <;> cases f : last w i <;> simp_all
    · intro h init i; rw [h i]
  have sub (v : List (I × Bool)) : (keep v).Sublist v := by
    induction v with
    | nil => rfl
    | cons p v ih =>
      cases p; simp only [keep]; split
      · exact ih.cons _
      · exact ih.cons_cons _
  have law (v : List (I × Bool)) : (∀ i,last (keep v) i=last v i) ∧
      (keep v).Nodup ∧ ∀ i b,(i,b) ∈ keep v ↔ last v i=some b := by
    induction v with
    | nil => simp [keep,last]
    | cons p v ih =>
      obtain ⟨j,c⟩ := p; obtain ⟨stable,nd,member⟩ := ih
      cases e : last v j with
      | none =>
        have eq : keep ((j,c)::v)=(j,c)::keep v := by simp [keep,e]
        rw [eq]; refine ⟨by intro i; simp only [last,stable],?_,?_⟩
        · simpa [member,e] using nd
        · intro i b; by_cases same : j=i
          · subst i; simp [e,member,last,eq_comm]
          · cases h : last v i <;> simp [h,same,Ne.symm same,member,last]
      | some d =>
        have eq : keep ((j,c)::v)=keep v := by simp [keep,e]
        rw [eq]; have stable' (i : I) : last ((j,c)::v) i=last v i := by
          by_cases same : j=i
          · subst i; simp [last,e]
          · cases h : last v i <;> simp [last,h,same]
        exact ⟨fun i => (stable i).trans (stable' i).symm,nd,fun i b => by rw [member,stable']⟩
  have miss (v : List (I × Bool)) (i : I) (none' : last v i=none) (b : Bool) : (i,b) ∉ v := by
    induction v with
    | nil => simp
    | cons p v ih =>
      obtain ⟨j,c⟩ := p; cases eq : last v i with
      | some d => simp [last,eq] at none'
      | none => have ne : j≠i := by rintro rfl; simp [last,eq] at none'
                simp [Ne.symm ne,ih eq]
  refine ⟨sub s,(char ..).2 (law s).1,?_,?_⟩
  · intro t perm; apply (char ..).2; intro i
    cases e : last t i with
    | some b =>
      have m := (sub t).subset (((law t).2.2 i b).2 e)
      exact (((law s).2.2 ..).1 (perm.mem_iff.mp m)).symm
    | none => cases f : last s i with
      | none => rfl
      | some b => exact (miss t i e b (perm.mem_iff.mpr (((law s).2.2 ..).2 f))).elim
  intro t h
  have perm : (keep t).Perm (keep s) := (List.perm_ext_iff_of_nodup (law t).2.1 (law s).2.1).2 (by
    rintro ⟨i,b⟩; simp only [(law s).2.2,(law t).2.2,(char t s).1 h])
  have le := (sub t).length_le; have eq := perm.length_eq; refine ⟨by omega,?_,List.Perm.length_eq⟩
  intro hit; have same := (sub t).eq_of_length (by omega); exact same ▸ perm

end WriteBasis
