/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisorGCDSum
import Mathlib.Tactic.NormNum

/-!
# Tests for splitting sums by greatest common divisor
-/

open Finset MetaMathlibExt

example (f : ℕ → ℂ) :
    (∑ d ∈ (0 : ℕ).divisors, ∑ h ∈ Icc 1 (0 / d) with Nat.Coprime (0 / d) h, f (h * d)) = 0 := by
  rw [← sum_Icc_eq_sum_divisors_coprime]
  simp

example (f : ℕ → ℂ) :
    (∑ d ∈ (1 : ℕ).divisors, ∑ h ∈ Icc 1 (1 / d) with Nat.Coprime (1 / d) h, f (h * d)) = f 1 := by
  rw [← sum_Icc_eq_sum_divisors_coprime]
  simp

example (f : ℕ → ℂ) :
    (∑ k ∈ Icc 1 6, f k) = (f 1 + f 5) + (f 2 + f 4) + f 3 + f 6 := by
  let fiberSix (d : ℕ) : Finset ℕ := filter (Nat.Coprime (6 / d)) (Icc 1 (6 / d))
  have hd : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  have h₁ : fiberSix 1 = {1, 5} := by decide
  have h₂ : fiberSix 2 = {1, 2} := by decide
  have h₃ : fiberSix 3 = {1} := by decide
  have h₆ : fiberSix 6 = {1} := by decide
  rw [sum_Icc_eq_sum_divisors_coprime]
  change (∑ d ∈ (6 : ℕ).divisors, ∑ h ∈ fiberSix d, f (h * d)) = _
  rw [hd]
  norm_num [sum_insert, h₁, h₂, h₃, h₆, add_assoc]
