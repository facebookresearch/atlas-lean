/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.Kurepa.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.Kurepa

example : leftFactorial 0 = 0 := by decide
example : leftFactorial 1 = 1 := by decide
example : leftFactorial 2 = 2 := by decide
example : leftFactorial 3 = 4 := by decide
example : leftFactorial 5 = 34 := by decide
example : leftFactorial 2 % 2 = 0 := by decide
example : leftFactorial 3 % 3 ≠ 0 := by decide
example (h : left_factorial_nondivisibility) :
    prime_left_factorial_nondivisibility := fun p hp _ => h p hp
example (h : prime_left_factorial_nondivisibility) : leftFactorial 3 % 3 ≠ 0 :=
  h 3 (by decide) Nat.prime_three
