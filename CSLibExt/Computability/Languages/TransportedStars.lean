/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
import Mathlib.Tactic

/-! # Transport under repeated word concatenation -/

@[expose] public section
namespace TransportedStars
open scoped Computability

/-- **Equal-count transport through a middle language.**
Suppose concatenating $A$ before $B$ gives the same language as concatenating $C$ after $B$.
For any two natural counts $i,j$, the words in $A^i B C^j$ are exactly those in
$B C^{i+j}$. In particular, moving any fixed number of factors across the middle preserves
that number. No regularity, nonemptiness, or unique factorization is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 1(f), p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the counted
form of the transport underlying the exercise. -/
theorem counted {α : Type*} (A B C : Language α) (h : A * B = B * C) (i j : Nat) :
    A^i*B*C^j = B*C^(i+j) := by
  have slide (n : Nat) : A^n*B = B*C^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc A^(n+1)*B = A^n*(A*B) := by rw [pow_succ,mul_assoc]
           _ = (A^n*B)*C := by rw [h,mul_assoc]
           _ = B*C^(n+1) := by rw [ih,pow_succ,mul_assoc]
  rw [slide,mul_assoc,pow_add]

/-- **The one-sided stars and the two-sided sandwich coincide.**
Under the language equation $AB=BC$, a word can pass arbitrarily many $A$ factors across
$B$ to become equally many $C$ factors on the right. Consequently $A^*B=BC^*=A^*BC^*$.
The stars include zero factors and the factors themselves may contain the empty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
Exercise 1(f), p. 9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for this identity; the proof expands the stars as unions of powers. -/
theorem transport {α : Type*} (A B C : Language α) (h : A * B = B * C) :
    A∗ * B = B * C∗ ∧ B * C∗ = A∗ * B * C∗ := by
  have single (n : Nat) : A^n*B = B*C^n := by simpa using counted A B C h n 0
  have eq : A∗ * B = B * C∗ := by
    simp only [Language.kstar_eq_iSup_pow,Language.iSup_mul,Language.mul_iSup,single]
  refine ⟨eq,?_⟩
  rw [eq,mul_assoc]; congr 1; exact (by simp)

end TransportedStars
