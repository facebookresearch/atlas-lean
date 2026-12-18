/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialFixedDivisorCover

/-! Regression tests for finite covers by divisors of integer polynomial values. -/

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

-- Both non-coprimality and a zero modulus are present in this family.
example (f : ℤ[X]) (h : ∀ x : ℤ, f.eval x = 0 ∨ 4 ∣ f.eval x ∨ 6 ∣ f.eval x) :
    (∀ x : ℤ, 4 ∣ f.eval x) ∨ (∀ x : ℤ, 6 ∣ f.eval x) := by
  let d : Option Bool → ℕ
    | none => 0
    | some true => 4
    | some false => 6
  obtain ⟨i, hi⟩ := exists_fixed_divisor_of_finite_cover d f (by
    intro x
    rcases h x with hx | h₄ | h₆
    · exact ⟨none, hx ▸ dvd_zero _⟩
    · exact ⟨some true, h₄⟩
    · exact ⟨some false, h₆⟩)
  cases i with
  | none =>
    left
    intro x
    have hx : f.eval x = 0 := by simpa [d] using hi x
    simp [hx]
  | some b =>
    cases b
    · exact Or.inr hi
    · exact Or.inl hi

-- If zero is the only modulus, it is a fixed divisor of the zero polynomial.
example : ∃ _i : Unit, ∀ x : ℤ, (0 : ℤ) ∣ (0 : ℤ[X]).eval x :=
  exists_fixed_divisor_of_finite_cover (fun _ : Unit => 0) 0 (fun _ => ⟨(), by simp⟩)
