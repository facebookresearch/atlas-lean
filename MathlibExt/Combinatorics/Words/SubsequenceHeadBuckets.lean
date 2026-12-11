/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Duplicate correction for distinct subsequences -/

@[expose] public section
namespace SubseqBuckets

/-- **Form the set of subsequence words, forgetting all positional multiplicities.**
Choose whether to omit the first letter or prepend it to a subsequence of the suffix.
The union is a set union, so coinciding words from the two branches contribute only once.
The empty input has exactly the empty subsequence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 1(d), p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This models the
distinct words counted in the exercise, including the empty word. -/
def words {A : Type*} [DecidableEq A] : List A → Finset (List A)
  | [] => {[]}
  | a::s => words s ∪ (words s).image (a::·)

/-- **Count from the right while remembering how many words start with each letter.**
Store the total count and a lookup table for nonempty words partitioned by their head.
Prepending $a$ makes a fresh copy of every old word, but every previously available word
starting with $a$ is already in that copy. Only the bucket for $a$ needs replacement.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 1(d), p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This computes the
exact count without listing position masks or resulting words. -/
def tally {A : Type*} [DecidableEq A] : List A → Nat × (A → Nat)
  | [] => (1,fun _ => 0)
  | a::s => let z := tally s; (2*z.1-z.2 a,Function.update z.2 a z.1)

private theorem mem {A : Type*} [DecidableEq A] (s w : List A) : w ∈ words s ↔ w.Sublist s := by
  induction s generalizing w with
  | nil => simp [words]
  | cons a s ih =>
    simp only [words,Finset.mem_union,Finset.mem_image,ih]; constructor
    · rintro (h|⟨u,h,rfl⟩)
      · exact h.cons _
      · exact h.cons_cons _
    · intro h; cases h with | cons _ h => exact Or.inl h | cons_cons _ h => exact Or.inr ⟨_,h,rfl⟩

private def bucket {A : Type*} [DecidableEq A] (s : Finset (List A)) (a : A) :=
  s.filter fun w => w.head?=some a

/-- **The total and every cached head bucket agree with their finite-set meanings.**
For any finite input word over a decidable alphabet, the first counter equals the number
of distinct subsequences including the word itself. The second gives exact head counts.
The total doubles in a prepend step precisely when the chosen head bucket
was empty, so repeated positions cannot simply be counted as independent new words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 1(d), p. 8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise gives
a positional upper bound. The algorithm and its exact duplicate correction are established
here. -/
theorem exactTally {A : Type*} [DecidableEq A] (s : List A) :
    (tally s).1=(words s).card ∧
    (∀ a, (tally s).2 a=((words s).filter (fun w => w.head?=some a)).card) ∧
    ∀ a, ((tally (a::s)).1=2*(tally s).1 ↔ a ∉ s) := by
  have exactCount (l : List A) : (tally l).1=(words l).card ∧
      ∀ a, (tally l).2 a=(bucket (words l) a).card := by
    induction l with
    | nil => exact ⟨rfl,fun a => by simp [tally,words,bucket,Finset.filter_singleton]⟩
    | cons a l ih =>
      let S := words l; let T := S.image (a::·)
      have all (b : A) : bucket (S∪T) b = if b=a then T else bucket S b := by
        ext w; cases w with
        | nil => by_cases e : b=a <;> simp [bucket,T,e]
        | cons x w =>
          have tail : (a::w).Sublist l → w.Sublist l := fun h =>
            (List.sublist_cons_self a w).trans h
          by_cases e : b=a <;> by_cases m : x=a <;> simp_all [bucket,T,S,mem] <;> grind
      have overlap : S ∩ T=bucket S a := by
        ext w; cases w with
        | nil => simp [T,bucket]
        | cons x w =>
          have tail : x::w ∈ S → w ∈ S := fun h =>
            (mem l w).2 ((List.sublist_cons_self x w).trans ((mem ..).1 h))
          simp [T,bucket]; grind
      have sc : T.card=S.card := Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)
      have cc := Finset.card_union_add_card_inter S T
      change 2*(tally l).1-(tally l).2 a=(S∪T).card ∧ _
      rw [overlap,sc] at cc; rw [ih.1,ih.2]; refine ⟨by dsimp [S] at *; omega,?_⟩
      intro b; change Function.update (tally l).2 a (tally l).1 b=(bucket (S∪T) b).card
      by_cases e : b=a <;> simp [all,e,sc,ih.1,ih.2,S]
  obtain ⟨h,q⟩ := exactCount s; refine ⟨h,q,?_⟩; intro a
  have empty : (bucket (words s) a).card=0 ↔ a ∉ s := by
    rw [Finset.card_eq_zero]; constructor
    · intro eq m; have incl : [a] ∈ bucket (words s) a := by simp [bucket,mem,m]
      simp [eq] at incl
    · intro n; apply Finset.eq_empty_iff_forall_notMem.mpr; intro w hw
      obtain ⟨hw,head⟩ := Finset.mem_filter.mp hw; cases w with
      | nil => simp at head
      | cons b t =>
        have eq : b=a := Option.some.inj head; subst b; exact n (((mem ..).1 hw).subset (by simp))
  have le := Finset.card_le_card (Finset.filter_subset (fun w : List A => w.head?=some a) (words s))
  change 2*(tally s).1-(tally s).2 a = 2*(tally s).1 ↔ _; rw [q,h,←empty]
  change (bucket (words s) a).card ≤ (words s).card at le; omega

end SubseqBuckets
