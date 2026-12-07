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

-- Both nontrivial divisors of 4 occur in the example, and their classes never intersect.
example : (4 : ℕ).divisors.filter (1 < ·) = {2, 4} := by decide

example (x : ℤ) : ¬ (x ≡ 1 [ZMOD 2] ∧ x ≡ 2 [ZMOD 4]) := by
  rintro ⟨h₁, h₂⟩
  have h := h₁.symm.trans (h₂.of_dvd (show (2 : ℤ) ∣ 4 by decide))
  exact (by decide : ¬ (1 ≡ 2 [ZMOD 2])) h

-- The constant residue assignment fails: 2 and 4 are not coprime and the residues agree.
example : ¬ IsCDCongruenceSetOf 4 (fun _ => 1) := by
  intro h
  exact isCDCongruenceSetOf_iff_not_modEq_gcd.mp h (d := 2) (e := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Int.ModEq.refl _)

-- One full period contains exactly the three covered positions 1, 2, 3.
private def coveredModFour : Finset ℕ :=
  (Finset.Icc 1 4).filter fun x : ℕ => (x : ℤ) ≡ 1 [ZMOD 2] ∨ (x : ℤ) ≡ 2 [ZMOD 4]

example : coveredModFour = {1, 2, 3} := by decide

example : (coveredModFour.card : ℝ) / 4 = 3 / 4 := by
  have hc : coveredModFour.card = 3 := by decide
  rw [hc]
  norm_num

example : ((2 : ℝ) ^ 2 - 1) / ((2 : ℝ) ^ 2 * ((2 : ℝ) - 1)) = 3 / 4 := by norm_num

open scoped Classical in
example (a : ℕ → ℤ) (ha : IsCDCongruenceSetOf (2 ^ 2) a) :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter fun x : ℕ =>
        ∃ d ∈ (2 ^ 2 : ℕ).divisors, 1 < d ∧ (x : ℤ) ≡ a d [ZMOD (d : ℤ)]).card : ℝ) / N)
      Filter.atTop (𝓝 (3 / 4)) := by
  have h := (isNonIntersecting_prime_pow_and_density 2 2 Nat.prime_two (by decide)).2 a ha
  norm_num at h ⊢
  exact h

end MathlibExtTest.ErdosGrahamPrimePowerCovering
