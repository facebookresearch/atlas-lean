/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Short append-only palindrome completions -/

@[expose] public section
namespace MirrorAppend

/-- **Choose the reverse of the shortest prefix whose removal leaves a palindrome.**
Test the suffixes from longest to shortest. At worst the empty suffix works, and the
entire word is then mirrored on the right. Ties between different blocks cannot occur.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
right-completion procedure uses the reversal criterion in the exercise. -/
def finish {A : Type*} [DecidableEq A] : List A → List A
  | [] => []
  | a::w => if (a::w).reverse=a::w then [] else finish w++[a]

/-- **The palindromic suffixes characterize every completion no longer than the input.**
With $k$ letters to append, the first $k$ letters dictate the whole appended block in
reverse order. The unpaired middle must already equal its reversal. Among all right
completions the procedure returns a shortest one, and it is the only one of its length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
defines palindromes and asks about their structure. The indexed criterion and shortest
completion are obtained here by cancellation of the outer blocks. -/
theorem spectrum {A : Type*} [DecidableEq A] (w : List A) :
    (∀ z : List A, z.length≤w.length → ((w++z).reverse=w++z ↔
      z=(w.take z.length).reverse ∧ (w.drop z.length).reverse=w.drop z.length)) ∧
    (w++finish w).reverse=w++finish w ∧
    ∀ z, (w++z).reverse=w++z → (finish w).length≤z.length ∧
      ((finish w).length=z.length → finish w=z) := by
  have cut (u z : List A) (le : z.length≤u.length) : (u++z).reverse=u++z ↔
      z=(u.take z.length).reverse ∧ (u.drop z.length).reverse=u.drop z.length := by
    let p := u.take z.length; let s := u.drop z.length
    have len : p.length=z.length := by simp [p,le]
    have join : p++s=u := List.take_append_drop ..
    change _ ↔ z=p.reverse ∧ s.reverse=s
    rw [←join,List.reverse_append,List.reverse_append]; constructor
    · intro eq; have h := congrArg (List.take z.length) eq
      have zz : z.reverse=p := by simpa [List.take_append,len] using h
      have back : z=p.reverse := by simp [←zz]
      refine ⟨back,?_⟩; rw [zz,←back] at eq; simpa [List.append_assoc] using eq
    · rintro ⟨hz,eq⟩; rw [hz,List.reverse_reverse,eq]; simp [List.append_assoc]
  refine ⟨cut w,?_⟩
  have opt (u : List A) : (u++finish u).reverse=u++finish u ∧ (finish u).length≤u.length ∧
      ∀ z, (u++z).reverse=u++z → (finish u).length≤z.length := by
    induction u with
    | nil => simp [finish]
    | cons a u ih =>
      by_cases p : (a::u).reverse=a::u
      · simp [finish,p]
      · have pal := ih.1; obtain ⟨bound,minimal⟩ := ih.2
        simp only [finish,ite_eq_right p,List.cons_append,List.length_append,List.length_cons,
          List.length_nil]; refine ⟨?_,by omega,?_⟩
        · simpa [List.reverse_cons,List.append_assoc] using congrArg (fun x => a::(x++[a])) pal
        · intro z h; cases z using List.reverseRecOn with
          | nil => exfalso; exact p (by simpa only [List.append_nil] using h)
          | append_singleton z b _ =>
            have hb := h; simp [List.reverse_cons,List.append_assoc] at hb
            have hmid : (u++z).reverse=u++z := by simp; grind
            have := minimal z hmid; simp; omega
  obtain ⟨pal,le,best⟩ := opt w; refine ⟨pal,fun z hz => ⟨best z hz,?_⟩⟩; intro e
  have a := ((cut _ _ le).1 pal).1; have b := ((cut _ _ (by omega)).1 hz).1
  rw [e] at a; exact a.trans b.symm

end MirrorAppend
