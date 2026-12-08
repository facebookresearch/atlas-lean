/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff
import Mathlib.Tactic.NormNum

/-!
# Tests for negabinary representations with digits one and an integer

Both signs of the power-of-three criterion, the exponent-zero cases, and incomplete
even and odd digit sets are exercised.

Statements from Dana Neidmann, [*Exact Covering System Digraphs of Degree 2 and
Non-Standard Binary Representations of
Integers*](https://math.colgate.edu/~integers/aa107/aa107.pdf),
INTEGERS 26 (2026), Article A107.
-/

namespace MathlibExtTest.NumberTheory.Digits
namespace ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff

open MetaMathlibExt

example : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 10) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j :=
  (negabinary_digits_one_a_complete_iff 10).mpr ⟨2, Or.inl (by norm_num)⟩

example : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = -8) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j :=
  (negabinary_digits_one_a_complete_iff (-8)).mpr ⟨2, Or.inr (by norm_num)⟩

example : ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 4) ∧
    0 = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j :=
  (negabinary_digits_one_a_complete_iff 4).mpr ⟨1, Or.inl (by norm_num)⟩ 0

example : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 0) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j :=
  (negabinary_digits_one_a_complete_iff 0).mpr ⟨0, Or.inr (by norm_num)⟩

example : ∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 2) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j :=
  (negabinary_digits_one_a_complete_iff 2).mpr ⟨0, Or.inl (by norm_num)⟩

example : ¬ (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 6) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) := by
  intro h
  obtain ⟨m, hm | hm⟩ := (negabinary_digits_one_a_complete_iff 6).mp h
  · cases m with
    | zero => norm_num at hm
    | succ m =>
      have hd : (3 : ℤ) ∣ 3 ^ (m + 1) := dvd_pow_self _ (by omega)
      have he : (3 : ℤ) ^ (m + 1) = 5 := by omega
      rw [he] at hd
      norm_num at hd
  · have hp : (0 : ℤ) ≤ 3 ^ m := pow_nonneg (by norm_num) _
    omega

example : ¬ (∀ z : ℤ, ∃ (k : ℕ) (b : ℕ → ℤ), (∀ j ≤ k, b j = 1 ∨ b j = 5) ∧
    z = ∑ j ∈ Finset.range (k + 1), b j * (-2) ^ j) := by
  intro h
  obtain ⟨m, hm | hm⟩ := (negabinary_digits_one_a_complete_iff 5).mp h
  · cases m with
    | zero => norm_num at hm
    | succ m =>
      have hd : (3 : ℤ) ∣ 3 ^ (m + 1) := dvd_pow_self _ (by omega)
      have he : (3 : ℤ) ^ (m + 1) = 4 := by omega
      rw [he] at hd
      norm_num at hd
  · have hp : (0 : ℤ) ≤ 3 ^ m := pow_nonneg (by norm_num) _
    omega

end ExactCoveringSystemDigraphNegabinaryDigitsOneACompleteIff
end MathlibExtTest.NumberTheory.Digits
