/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-!
# Factorization in the even integers

Here indecomposability refers to multiplication inside the even integers. It is not primality
in the ambient ring of integers.
-/

namespace MathlibExt.NumberTheory

/-- **The even indecomposables are twice the odds, and 36 factors into them in two ways.**
In the even integers, an element is indecomposable, meaning not a product of two even integers,
exactly when it is divisible by $2$ but not by $4$. Thus $36=2\cdot18=6\cdot6$ gives two different
factorizations into indecomposables.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 1, §3,
even-integers example, p. 16,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf>. -/
public theorem even_integer_indecomposables_and_thirty_six :
    let atom (z : ℤ) := Even z ∧ ¬ ∃ a b : ℤ, Even a ∧ Even b ∧ a * b = z
    (∀ z, atom z ↔ Even z ∧ ¬ 4 ∣ z) ∧
      ∃ s t : Multiset ℤ, s ≠ t ∧ s = {2, 18} ∧ t = {6, 6} ∧
        s.prod = 36 ∧ t.prod = 36 ∧ (∀ a ∈ s, atom a) ∧ (∀ b ∈ t, atom b) := by
  intro atom
  have iff_atom (z : ℤ) : atom z ↔ Even z ∧ ¬ 4 ∣ z := by
    have h : (∃ a b : ℤ, Even a ∧ Even b ∧ a * b = z) ↔ 4 ∣ z := by
      constructor
      · rintro ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, rfl⟩; exact ⟨a * b, by ring⟩
      · rintro ⟨k, rfl⟩; exact ⟨2, k+k, by decide, ⟨k, rfl⟩, by ring⟩
    exact and_congr_right' (not_congr h)
  refine ⟨iff_atom, {2, 18}, {6, 6}, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    exact ⟨(iff_atom 2).mpr (by decide), (iff_atom 18).mpr (by decide)⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self,
      forall_eq]; exact (iff_atom 6).mpr (by decide)

end MathlibExt.NumberTheory
