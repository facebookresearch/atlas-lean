/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/70823.lean` (Formal Conjectures):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq

/-!
# OEIS A070823

Defines the decimal concatenation recurrence and proves that not every term past `a(2)`
is both divisible by 3 and of the form `2^j·3^k` times a squarefree number. The square
factor `13²` in `a(20)` survives removal of powers of two and three.

Source: OEIS A070823, https://oeis.org/A070823; formal-conjectures
OEIS/70823.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/70823.lean.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA70823Wanted

/-- Digits of `n` base 10 (1 digit for 0). -/
def numDigitsBase10 (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.log 10 n + 1

/-- Concatenate `x` followed by `y` base 10. -/
def concatenate (x y : ℕ) : ℕ :=
  x * 10 ^ (numDigitsBase10 y) + y

/-- The concatenation recurrence. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 =>
    let cat1 := concatenate (a (n + 2)) (a (n + 1))
    let cat2 := concatenate (a (n + 1)) (a (n + 2))
    ((cat1 : ℤ) - (cat2 : ℤ)).natAbs

/-! The universal claim negated by `conjecture` requires each term past `a(2)` to be both
    divisible by 3 and equal to `2^j·3^k` times a squarefree number. -/

/-- Terms past `a(2)` are not all `2^j·3^k` times a squarefree. -/
def conjecture : Prop :=
  ¬ ∀ (n : ℕ), 2 < n →
    a n ≡ 0 [MOD 3] ∧
      ∃ j k s : ℕ, a n = 2 ^ j * 3 ^ k * s ∧ Squarefree s

/-- **Conjecture holds.** -/
public theorem conjecture_holds : conjecture := by
  intro h
  obtain ⟨j, k, s, heq, hsf⟩ := (h 20 (by decide)).2
  have hdvd : 13 * 13 ∣ a 20 := by decide +kernel
  rw [heq] at hdvd
  have hc : Nat.Coprime (13 * 13) (2 ^ j * 3 ^ k) :=
    ((by decide : Nat.Coprime (13 * 13) 2).pow_right j).mul_right
      ((by decide : Nat.Coprime (13 * 13) 3).pow_right k)
  have hunit := hsf 13 (hc.dvd_of_dvd_mul_left hdvd)
  exact (by decide : ¬ IsUnit (13 : ℕ)) hunit

end MathlibExt.NumberTheory.OeisA70823Wanted
