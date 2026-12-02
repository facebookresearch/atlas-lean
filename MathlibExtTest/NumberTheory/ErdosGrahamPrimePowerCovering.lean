/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosGrahamPrimePowerCovering
import Mathlib.Tactic.NormNum

/-! # Tests for prime-power coprime-disjoint congruence sets -/

namespace MathlibExtTest.ErdosGrahamPrimePowerCovering

open MathlibExt.NumberTheory.ErdosGrahamCoveringWanted
open MathlibExt.NumberTheory.ErdosGrahamPrimePowerCovering
open scoped Topology

-- Modulo 2 the only nontrivial divisor is 2, so its one class is coprime-disjoint.
example : IsNonIntersecting (2 ^ 1) := by
  rw [pow_one]
  exact isNonIntersecting_of_prime Nat.prime_two

-- The representative `-1` covers exactly the odd positions in this initial segment.
example : ((2 ^ 1 : ℕ).divisors.filter (1 < ·)) = {2} := by
  rw [pow_one, Nat.Prime.divisors Nat.prime_two]
  decide

example : ((Finset.Icc 1 6).filter fun x : ℕ => (x : ℤ) ≡ -1 [ZMOD 2]) = {1, 3, 5} := by
  decide

example : (((2 : ℝ) ^ 1 - 1) / ((2 : ℝ) ^ 1 * ((2 : ℝ) - 1))) = 1 / 2 := by norm_num

open scoped Classical in
example (a : ℕ → ℤ) (ha : IsCDCongruenceSetOf (2 ^ 1) a) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ d ∈ (2 ^ 1 : ℕ).divisors, 1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)]).card : ℝ) / N)
      Filter.atTop (𝓝 (1 / 2)) := by
  have h := (isNonIntersecting_prime_pow_and_density 2 1 Nat.prime_two le_rfl).2 a ha
  norm_num at h ⊢
  exact h

end MathlibExtTest.ErdosGrahamPrimePowerCovering
