/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Correct
import CSLibExt.Algorithms.Lean.NumberTheory.AKS.RefCorrect
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for the AKS primality test

The arithmetic form of the test runs on small inputs, through each of its branches: a prime
below its modulus, a prime above its modulus (so the polynomial congruences are checked), a
product of two primes, and a perfect power. It agrees with primality on every input.
-/

public section

namespace CSLibExtTest.Algorithms.Lean.NumberTheory.AKS

open Cslib.Algorithms.Lean.AKS Cslib.Algorithms.Lean.AKS.Ref

/-- The modulus for `31` is `29`: `31 ≡ 2 (mod 29)` has order `28 > size 31 ^ 2 = 25`. -/
example : aksRRef 31 = 29 := by decide +kernel

example : aksRef 7 = true := by decide +kernel

example : aksRef 31 = true := by decide +kernel

example : aksRef 91 = false := by decide +kernel

example : aksRef 64 = false := by decide +kernel

example : aksRef 1 = false := by decide +kernel

example : aksTest 97 = true := (aksTest_iff_prime 97).2 (by norm_num)

example (p : ℕ) (hp : p.Prime) : aksRef p = true := by
  rw [aksRef_eq_aksTest]
  exact (aksTest_iff_prime p).2 hp

end CSLibExtTest.Algorithms.Lean.NumberTheory.AKS
