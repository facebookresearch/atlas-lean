/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialFixedDivisorCover

open Polynomial

example (f : ℤ[X]) (h : ∀ x : ℤ, 2 ∣ f.eval x ∨ 3 ∣ f.eval x) :
    (∀ x : ℤ, 2 ∣ f.eval x) ∨ (∀ x : ℤ, 3 ∣ f.eval x) := by
  let d (i : Bool) : ℕ := if i then 2 else 3
  have hc : Pairwise fun i j => (d i).Coprime (d j) := by
    intro i j hij
    cases i <;> cases j <;> first | exact (hij rfl).elim | decide
  obtain ⟨i, hi⟩ := exists_fixed_divisor_of_cover d (by decide) hc f (by
    intro x; rcases h x with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩)
  cases i
  · exact Or.inr hi
  · exact Or.inl hi
