/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Sampling successive powers of two in a finite word -/

@[expose] public section
namespace HalvingSubsequence

/-- **Take letters at even one-based positions.**
The first letter is skipped, the second is kept, and the pattern repeats. A final unpaired
letter is discarded. The alphabet need not have a decidable equality.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 13 and 18, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This gives the
even-position operation used by the recursion in Exercise 18. -/
def evens {A : Type*} : List A → List A
  | _ :: b :: w => b :: evens w
  | _ => []

private theorem half {A : Type*} : ∀ w : List A, (evens w).length = w.length/2
  | [] => by simp [evens]
  | [_] => by simp [evens]
  | _::b::w => by simp [evens,half w]; omega

private theorem evenAt {A : Type*} : ∀ (w : List A) (i : Nat), (evens w)[i]? = w[2*i+1]?
  | [], _ => by simp [evens]
  | [a], i => by simp [evens]
  | _::b::w, 0 => rfl
  | a::b::w, i+1 => by rw [show 2*(i+1)+1 = (2*i+1)+1+1 by omega]; exact evenAt w i

/-- **Emit a first letter, discard odd positions, and repeat.**
A nonempty input emits its head and continues with its even-position subsequence. Empty
input terminates without emitting anything. Thinning is performed on the entire current
word, not on the tail after removing its head.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 13 and 18, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
displayed logarithmic string recursion. -/
def sample {A : Type*} : List A → List A
  | [] => []
  | a::w => a :: sample (evens (a::w))
termination_by w => w.length
decreasing_by rw [half]; simp; omega

/-- **The selected letters occur exactly at powers of two.**
For any word and every zero-based output index $j$, lookup returns the input letter at
one-based position $2^j$, or no value if that position is past the end. The length is the
binary size of the original length (zero for empty input), equivalently the ceiling of the
base-two logarithm of one plus that length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercises 13 and 18, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for the logarithmic length; the indexed formula proves which letters account for it. -/
theorem profile {A : Type*} (w : List A) :
    (∀ j : Nat, (sample w)[j]? = w[2^j-1]?) ∧ (sample w).length = w.length.size := by
  have elem : ∀ (i : Nat) (u : List A), (sample u)[i]? = u[2^i-1]? := by
    intro i; induction i with
    | zero => intro u; cases u <;> simp [sample]
    | succ i ih =>
      intro u; cases u with
      | nil => simp [sample]
      | cons a u =>
        rw [sample,List.getElem?_cons_succ,ih,evenAt]
        congr 1; rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
  refine ⟨fun j => elem j w,?_⟩
  have bounds (j : Nat) : j < (sample w).length ↔ j < w.length.size := by
    rw [Nat.lt_size]
    have e : (sample w)[j]? = none ↔ w[2^j-1]? = none := by rw [elem]
    rw [List.getElem?_eq_none_iff,List.getElem?_eq_none_iff] at e
    have := Nat.two_pow_pos j; omega
  have a := bounds (sample w).length; have b := bounds w.length.size; omega

end HalvingSubsequence
