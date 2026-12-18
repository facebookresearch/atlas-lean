/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ArithmeticProgressionQuadraticReducible
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for reducibility of arithmetic-progression quadratics
-/

open Polynomial MetaMathlibExt

example : (∑ i ∈ Finset.range 3, C ((1 : ℤ) + i * 7) * X ^ (2 - i)) =
    (X + 3) * (X + 5) := by
  norm_num [Finset.sum_range_succ]
  ring

example : {a : ℕ | 0 < a ∧ a.Coprime 7 ∧
    ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * 7) * X ^ (2 - i))}.ncard = 1 := by
  have hp : (7 : ℕ).primeFactors = {7} := (by decide : Nat.Prime 7).primeFactors
  have hs : ∀ p ∈ (7 : ℕ).primeFactors, p % 3 = 1 := by simp [hp]
  simpa [hp] using (arithProgPoly_two_reducible_iff (d := 7) (by decide)).2 hs

example (a : ℕ) (ha : 0 < a) (hc : a.Coprime 5) :
    Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * 5) * X ^ (2 - i)) := by
  by_contra h
  have H := (arithProgPoly_two_reducible_iff (d := 5) (by decide)).1.1 ⟨a, ha, hc, h⟩
  exact (by decide : ¬ 5 % 3 = 1)
    (H 5 (Nat.mem_primeFactors.mpr ⟨by decide, dvd_rfl, by decide⟩))

-- Two distinct split primes give two solutions, rather than one for each prime power.
example : {a : ℕ | 0 < a ∧ a.Coprime 91 ∧
    ¬ Irreducible (∑ i ∈ Finset.range 3, C ((a : ℤ) + i * 91) * X ^ (2 - i))}.ncard = 2 := by
  have hp : (91 : ℕ).primeFactors = {7, 13} := by
    rw [show 91 = 7 * 13 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (by decide : Nat.Prime 7).primeFactors, (by decide : Nat.Prime 13).primeFactors]
    decide
  have hs : ∀ p ∈ (91 : ℕ).primeFactors, p % 3 = 1 := by simp [hp]
  simpa [hp] using (arithProgPoly_two_reducible_iff (d := 91) (by decide)).2 hs
