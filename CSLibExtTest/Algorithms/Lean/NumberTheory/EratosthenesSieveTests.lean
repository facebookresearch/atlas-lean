/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.NumberTheory.EratosthenesSieve

/-!
# Eratosthenes sieve tests

Import the implementation bodies for kernel evaluation of the public sieve.
-/

open Cslib.Algorithms.Lean.EratosthenesSieve

example : sieveCount 0 = 0 := by decide
example : sieveCount 1 = 0 := by decide
example : sieveCount 2 = 1 := by decide
example : sieveCount 20 = 8 := by decide

example : (sieveArr 2).get! 0 = 0 := by decide
example : (sieveArr 2).get! 1 = 0 := by decide
example : (sieveArr 2).get! 2 = 1 := by decide
example : (sieveArr 9).get! 9 = 0 := by decide
example : (sieveArr 11).get! 11 = 1 := by decide

example (n : Nat) : (sieveArr n).size = n + 1 :=
  size_sieveArr n

example (n i : Nat) (hi : i ≤ n) : (sieveArr n).get! i ≠ 0 ↔ i.Prime :=
  get!_sieveArr_ne_zero_iff n i hi

example (n : Nat) : sieveCount n = Nat.primeCounting n :=
  sieveCount_eq_primeCounting n

example : sieveCount 20 = Nat.primeCounting 20 := by decide
