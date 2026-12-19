/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! # Square words obtained by appending a short suffix -/

@[expose] public section
namespace SquareTail

/-- **Test whether the input is a prefix of a square of the proposed half length.**
For $k$ at most the input length, the first $k$ letters must be the root; the remaining
letters must be its prefix. The test permits the empty root on the empty input.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 1(b), p. 16; Lecture 1, Exercise 7, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is a
split-position criterion for the square language in the exercise. -/
def Fits {A : Type*} (w : List A) (k : Nat) := k≤w.length ∧ w.drop k <+: w.take k

/-- **List candidate half lengths in increasing order and append the missing root suffix.**
The scan starts at the full length, which always fits. Every fitting candidate can only
reduce the best length. The output is the extension alone, not the completed square.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 1(b), p. 16; Lecture 1, Exercise 7, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
shortest-completion algorithm here reduces to finite prefix comparisons. -/
def finish {A : Type*} [DecidableEq A] (w : List A) :=
  let k := (List.range (w.length+1)).foldr (fun i best =>
    if i≤w.length ∧ w.drop i <+: w.take i then min i best else best) w.length
  (w.take k).drop (w.length-k)

/-- **The least compatible root length gives the unique shortest appended block.**
For any appended block of length at most the input length, the square condition forces a
unique half length and fixes the block as the unused suffix of that root. A longer append
cannot beat the completion obtained by taking two copies of the original input. Thus the
minimum is global, including among completions longer than the input.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 1(b), p. 16; Lecture 1, Exercise 7, p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source asks to
recognize squares. The complete short-extension spectrum, finite scan and uniqueness of its
shortest answer are derived here. -/
theorem shortest {A : Type*} [DecidableEq A] (w : List A) :
    (∀ z : List A, z.length≤w.length → ((∃ u,w++z=u++u) ↔
      ∃ k, Fits w k ∧ z=(w.take k).drop (w.length-k))) ∧
    (∃ u,w++finish w=u++u) ∧ ∀ z, (∃ v,w++z=v++v) → (finish w).length≤z.length ∧
      ((finish w).length=z.length → finish w=z) := by
  have makes (k : Nat) (fit : Fits w k) :
      w++(w.take k).drop (w.length-k)=w.take k++w.take k := by
    obtain ⟨le,h⟩ := fit; obtain ⟨v,eq⟩ := h
    have len := congrArg List.length eq; simp [List.length_take,le] at len
    have d : (w.take k).drop (w.length-k)=v := by rw [←eq]; simp
    rw [d]; calc
      w++v=(w.take k++w.drop k)++v := by rw [List.take_append_drop]
      _=w.take k++w.take k := by rw [List.append_assoc,eq]
  have must (z v : List A) (e : w++z=v++v) (le : z.length≤w.length) :
      Fits w v.length ∧ z=(w.take v.length).drop (w.length-v.length) := by
    have len := congrArg List.length e; simp at len
    have vlen : v.length≤w.length := by omega
    have h : w.take v.length=v := by
      simpa [List.take_append,Nat.sub_eq_zero_of_le vlen] using congrArg (List.take v.length) e
    have t : w.drop v.length++z=v := by
      simpa [List.drop_append,Nat.sub_eq_zero_of_le vlen] using congrArg (List.drop v.length) e
    refine ⟨⟨vlen,⟨z,t.trans h.symm⟩⟩,?_⟩
    have d := congrArg (List.drop (w.length-v.length)) (t.trans h.symm)
    simpa [List.drop_append] using d
  let choose (i best : Nat) : Nat := if i≤w.length ∧ w.drop i <+: w.take i then min i best else best
  have least (xs : List Nat) : Fits w (xs.foldr choose w.length) ∧
      ∀ i ∈ xs, Fits w i → xs.foldr choose w.length ≤ i := by
    induction xs with
    | nil => simp [Fits]
    | cons a xs ih =>
      simp only [List.foldr_cons, List.mem_cons]; by_cases hit : Fits w a
      · have ee (j : Nat) : choose a j=min a j := by simp [choose,show a≤w.length ∧ _ from hit]
        rw [ee]
        constructor
        · cases le_total a (xs.foldr choose w.length) with
          | inl h => simpa [min_eq_left h] using hit
          | inr h => simpa [min_eq_right h] using ih.1
        · intro i hi fi; rcases hi with rfl|mem
          · exact min_le_left ..
          · exact le_trans (min_le_right ..) (ih.2 i mem fi)
      · have ee (j : Nat) : choose a j=j := by simp [choose,show ¬(a≤w.length ∧ _) from hit]
        rw [ee]
        exact ⟨ih.1,fun i hi fi => ih.2 i (hi.resolve_left (by rintro rfl; exact hit fi)) fi⟩
  let k := (List.range (w.length+1)).foldr choose w.length
  have hk : Fits w k := (least _).1
  have result : finish w=(w.take k).drop (w.length-k) := rfl
  have chosen := makes k hk; rw [←result] at chosen
  refine ⟨fun z le => ⟨fun ⟨v,e⟩ => ⟨_,must z v e le⟩,fun ⟨j,hj,eq⟩ => ⟨_,eq ▸ makes j hj⟩⟩,
    ⟨_,chosen⟩,?_⟩; intro z hz
  obtain ⟨v,e⟩ := hz; have vl := congrArg List.length e; have kl := congrArg List.length chosen
  simp [List.length_take,min_eq_left hk.1] at kl; simp at vl
  by_cases le : z.length≤w.length
  · have f := must z v e le
    have bound : k≤v.length := (least _).2 _ (List.mem_range.mpr (by have := f.1.1; omega)) f.1
    refine ⟨by omega,?_⟩; intro same
    have sameK : v.length=k := by omega
    have zz := f.2; rw [sameK] at zz; exact result.trans zz.symm
  · have lim := hk.1; refine ⟨by omega,?_⟩; omega

end SquareTail
