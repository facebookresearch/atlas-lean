/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Binary length overhead in certificates of compositeness -/

@[expose] public section
namespace FactorBudget

/-- **Two positive factors cost either zero or one extra bit in total.**
Count just the binary digits, without tuple delimiters or leading zeroes. For factors of
lengths $p,q$, the product has length $p+q$ exactly when it reaches $2^{p+q-1}$. Otherwise
its length is $p+q-1$. In particular the two pieces of a compositeness witness fit in at
most one bit beyond the binary length of the input.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, equations (6.1)–(6.2), pp. 206–207,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text allows two
extra bits. The sharper cutoff here follows from the extreme values at the two prescribed
factor lengths. -/
theorem pair (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (a*b).size ≤ a.size+b.size ∧ a.size+b.size ≤ (a*b).size+1 ∧
    ((a*b).size = a.size+b.size ↔ 2^(a.size+b.size-1) ≤ a*b) := by
  have ap := Nat.size_pos.mpr ha; have bp := Nat.size_pos.mpr hb
  have top : (a*b).size ≤ a.size+b.size := Nat.size_le.mpr (by
    rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b))
  have amin : 2^(a.size-1) ≤ a := Nat.lt_size.mp (by omega)
  have bmin : 2^(b.size-1) ≤ b := Nat.lt_size.mp (by omega)
  have low := Nat.lt_size.mpr (show 2^(a.size-1+(b.size-1)) ≤ a*b from
    by rw [pow_add]; exact Nat.mul_le_mul amin bmin)
  refine ⟨top,by omega,?_⟩; rw [←Nat.lt_size]; omega

/-- **Overhead accumulates by at most one bit per join of a positive factor list.**
Given a leading factor and any finite tail, the sum of the individual digit lengths lies
between the product length and that length plus the number of tail factors. The upper
bound is sharp even with no ones: any nonempty list consisting only of twos attains it.
That family represents certificates of products, not necessarily factorizations of fixed arity two.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.3, equations (6.1)–(6.2), pp. 206–207,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This extends the
binary witness accounting of the example to arbitrarily many factors. -/
theorem chain (a : Nat) (xs : List Nat) (ha : 0 < a) (pos : ∀ x ∈ xs, 0 < x) :
    let cost := a.size+(xs.map Nat.size).sum
    (a*xs.prod).size ≤ cost ∧ cost ≤ (a*xs.prod).size+xs.length ∧
    (2^(xs.length+1)).size+xs.length = 2*(xs.length+1) := by
  have bounds (n : Nat) (ys : List Nat) (hn : 0 < n) (h : ∀ x ∈ ys, 0 < x) :
      (n*ys.prod).size ≤ n.size+(ys.map Nat.size).sum ∧
      n.size+(ys.map Nat.size).sum ≤ (n*ys.prod).size+ys.length := by
    induction ys generalizing n with
    | nil => simp
    | cons x ys ih =>
      have hx := h x (by simp); have q := pair n x hn hx
      have r := ih (n*x) (Nat.mul_pos hn hx) (fun y hy => h y (by simp [hy]))
      simp only [List.prod_cons,List.map_cons,List.sum_cons,List.length_cons,←Nat.mul_assoc]; omega
  have q := bounds a xs ha pos
  exact ⟨q.1,q.2,by rw [Nat.size_pow]; omega⟩

end FactorBudget
