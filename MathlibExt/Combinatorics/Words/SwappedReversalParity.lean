/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Pair swapping and the parity of a word's length -/

@[expose] public section
namespace SwapRev

/-- **Interchange successive disjoint pairs starting on the left.**
An unpaired final symbol stays in place. This operation does not compare symbols and
therefore applies without any decidability assumption on the alphabet.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 10, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the exercise's pair swap on general words. -/
def swap {A : Type*} : List A → List A
  | a::b::s => b::a::swap s
  | s => s

private theorem suffix {A : Type*} (u v : List A) (e : u.length % 2 = 0) :
    swap (u++v)=swap u++swap v := by
  induction u using swap.induct with
  | case1 a b s ih => simp only [List.length_cons] at e; simp [swap,ih (by omega)]
  | case2 s h => cases s with
    | nil => rfl
    | cons a t => cases t with
      | nil => simp at e
      | cons b t => exact False.elim (h _ _ _ rfl)

private theorem evenRev {A : Type*} (s : List A) (e : s.length % 2 = 0) :
    swap s.reverse=(swap s).reverse := by
  induction s using swap.induct with
  | case1 a b s ih =>
    have even : s.length % 2 = 0 := by simp at e; omega
    have form : (a::b::s).reverse=s.reverse++[b,a] := by simp [List.append_assoc]
    rw [form,suffix _ _ (by simpa using even),ih even]; simp [swap,List.append_assoc]
  | case2 s h => cases s with
    | nil => rfl
    | cons a t => cases t with
      | nil => rfl
      | cons b t => exact False.elim (h _ _ _ rfl)

private theorem shifted {A : Type*} (a : A) (s : List A) :
    swap (a::s)=a::swap s ↔ ∀ x ∈ s, x=a := by
  induction s generalizing a with
  | nil => simp [swap]
  | cons b s ih =>
    change b::a::swap s = a::swap (b::s) ↔ _
    rw [List.cons.injEq,List.forall_mem_cons]; constructor
    · rintro ⟨rfl,e⟩; exact ⟨rfl,(ih _).mp e.symm⟩
    · rintro ⟨rfl,h⟩; exact ⟨rfl,((ih _).mpr h).symm⟩

/-- **Pair swapping commutes with reversal exactly on even words and constant odd words.**
If the length is even, reading from the opposite end picks the same pairs in reverse order.
For odd length it picks the shifted pairing instead. The two pairings give equal output
only if adjacent constraints propagate a single value through the entire word. Empty and
one-symbol words are included, with no nonempty-alphabet hypothesis.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 10, p. 10, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the even identity. The converse description at odd length is proved
here. -/
theorem classify {A : Type*} (w : List A) : swap w.reverse=(swap w).reverse ↔
    w.length % 2 = 0 ∨ ∃ a, ∀ x ∈ w, x=a := by
  by_cases e : w.length % 2 = 0
  · exact iff_of_true (evenRev w e) (Or.inl e)
  cases w with
  | nil => simp at e
  | cons a s =>
    have even : s.length % 2 = 0 := by simp at e; omega
    have eq : swap (a::s).reverse = (a::swap s).reverse := by
      rw [List.reverse_cons,suffix _ _ (by simpa using even),evenRev s even]; simp [swap]
    rw [eq,List.reverse_inj,eq_comm,shifted]; simp only [e,false_or,List.forall_mem_cons]
    constructor
    · intro h; exact ⟨a,rfl,h⟩
    · rintro ⟨_,rfl,h⟩; exact h

end SwapRev
