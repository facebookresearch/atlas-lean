/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem307.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem307

example : (∑ p ∈ ({2, 3} : Finset ℕ), (p : ℚ)⁻¹) = 5 / 6 := by norm_num
example : (∑ p ∈ (∅ : Finset ℕ), (p : ℚ)⁻¹) = 0 := by simp
example : ¬ Nat.Prime 1 := by decide
example (h : reciprocal_prime_sum_product_one_exists) :
    ∃ P Q : Finset ℕ, P.Nonempty ∧ Q.Nonempty ∧
      (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) := by
  rcases h with ⟨P, Q, hP, hQ, heq⟩
  have hp : P.Nonempty := by
    by_contra hh
    have : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    simp [this] at heq
  have hq : Q.Nonempty := by
    by_contra hh
    have : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
    simp [this] at heq
  exact ⟨P, Q, hp, hq, hP, hQ⟩
