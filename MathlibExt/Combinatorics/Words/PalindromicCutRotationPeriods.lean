/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Two palindromic pieces and the rotations that implement reversal -/

@[expose] public section
namespace MirrorCuts

/-- **Mark a cut when both its adjacent factors read the same in either direction.**
An empty factor counts as a palindrome. In the indexing test only gaps between zero and
the word length are needed. Distinct cuts can produce the same rotated word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This tests two
simultaneous instances of the source's reversal criterion. -/
def Good {A : Type*} (w : List A) (k : Nat) :=
  (w.take k).reverse=w.take k ∧ (w.drop k).reverse=w.drop k

/-- **Reversing a rotation cut is equivalent to factoring into two palindromes.**
Precisely, moving the indicated prefix to the back gives the reversed word exactly for a
marked cut. For any successful cut $c$, moving another $d$ positions succeeds just when
rotation by $d$ fixes the original word. Thus successful cuts form either the empty set
or a translate of the rotational symmetries; the finite cardinality statement counts
one representative per gap modulo the positive length, not distinct output strings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 24, pp. 14–15; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
palindromes and cyclic shifts separately. The cut criterion and the resulting translate of the
preserving offsets are proved here. -/
theorem cuts {A : Type*} [DecidableEq A] (w : List A) :
    (∀ k≤w.length, Good w k ↔ w.rotate k=w.reverse) ∧
    ∀ n, w.length=n+1 → ∀ c : Fin (n+1), Good w c.val →
      (∀ d : Fin (n+1), Good w (c+d).val ↔ w.rotate d.val=w) ∧
      (Finset.univ.filter (fun i : Fin (n+1) => decide ((w.take i.val).reverse=w.take i.val ∧
        (w.drop i.val).reverse=w.drop i.val))).card=
        (Finset.univ.filter (fun i : Fin (n+1) => decide (w.rotate i.val=w))).card := by
  classical
  have basic (k : Nat) (le : k≤w.length) : Good w k ↔ w.rotate k=w.reverse := by
    let p := w.take k; let s := w.drop k
    have e : p++s=w := List.take_append_drop ..
    have rev : w.reverse=s.reverse++p.reverse := by rw [←e,List.reverse_append]
    rw [List.rotate_eq_drop_append_take le,rev]; change (p.reverse=p ∧ s.reverse=s) ↔ s++p=_
    constructor
    · rintro ⟨a,b⟩; rw [a,b]
    · intro eq; have front := congrArg (List.take s.length) eq
      have tail := congrArg (List.drop s.length) eq
      exact ⟨by simpa [List.drop_append,eq_comm] using tail,
        by simpa [List.take_append,eq_comm] using front⟩
  refine ⟨basic,?_⟩; intro n size c gc
  have flip := (basic c (by omega)).1 gc
  have law (d : Fin (n+1)) : Good w (c+d).val ↔ w.rotate d.val=w := by
    have modId (v : Nat) : w.rotate (v%(n+1))=w.rotate v := by rw [←size,List.rotate_mod]
    rw [basic _ (by have := (c+d).isLt; omega),←flip,Fin.val_add,modId]
    rw [Nat.add_comm,←List.rotate_rotate,List.rotate_eq_rotate]
  refine ⟨law,?_⟩
  let good := Finset.univ.filter (fun i : Fin (n+1) => decide ((w.take i.val).reverse=w.take i.val ∧
      (w.drop i.val).reverse=w.drop i.val))
  let fix := Finset.univ.filter (fun i : Fin (n+1) => decide (w.rotate i.val=w))
  have mem (i : Fin (n+1)) : i ∈ good ↔ Good w i.val := by simp [good,Good]
  have same : fix.image (c+·)=good := by
    ext i; constructor
    · rintro h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      exact (mem _).2 ((law j).2 (by simpa [fix] using hj))
    · intro h; refine Finset.mem_image.mpr ⟨i-c,?_,by abel⟩
      have hit : Good w (c+(i-c)).val := by simpa using (mem _).1 h
      simpa [fix] using (law _).1 hit
  change good.card=fix.card; rw [←same]
  exact Finset.card_image_of_injective _ (add_right_injective c)

end MirrorCuts
