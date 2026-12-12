/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277

/-!
# Tests for abundant numbers whose divisors carry no covering system

At abundance threshold `2`, every residue assignment misses an entire arithmetic progression
with a period greater than one.
-/

namespace MathlibExtTest.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277

open MathlibExt.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277Wanted

private theorem twice_abundant_uncovered_progressions :
    ∃ n : ℕ, 1 < n ∧ 2 * (n : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) ∧
      ∀ a : ℕ → ℤ, ∃ x : ℤ, ∀ k : ℤ, ∀ d ∈ n.divisors, 1 < d →
        ¬ x + k * n ≡ a d [ZMOD d] := by
  obtain ⟨n, hsum, hmiss⟩ := abundantNonCoveringNumbers_holds 2
  have hn0 : n ≠ 0 := by
    intro hn
    subst n
    simp at hsum
  have hn1 : n ≠ 1 := by
    intro hn
    subst n
    norm_num at hsum
  refine ⟨n, by omega, hsum, ?_⟩
  intro a
  obtain ⟨x, hx⟩ := hmiss a
  refine ⟨x, ?_⟩
  intro k d hd hd1 hmod
  apply hx d hd hd1
  have hdvd : (d : ℤ) ∣ (n : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.mem_divisors.mp hd).1
  exact (Int.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right hdvd k)).trans hmod

end MathlibExtTest.NumberTheory.AbundantNonCoveringDivisorsErdosProblem277
