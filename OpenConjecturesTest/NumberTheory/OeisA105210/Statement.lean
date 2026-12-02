/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Tactic.NormNum.LegendreSymbol
import OpenConjectures.NumberTheory.OeisA105210.Statement

open OpenConjectures.NumberTheory.OeisA105210

private theorem factors : Nat.primeFactors 393 = {3, 131} := by
  have h : 393 = 3 * 131 := by decide
  rw [h, Nat.primeFactors_mul (by decide) (by decide),
    Nat.Prime.primeFactors (by decide : Nat.Prime 3),
    Nat.Prime.primeFactors (by decide : Nat.Prime 131)]
  rfl
example : sumRelevantPrimeFactors 393 = 134 := by
  norm_num [sumRelevantPrimeFactors, factors]
example : sumRelevantPrimeFactors 7 = 0 := by
  rw [sumRelevantPrimeFactors, Nat.Prime.primeFactors (by decide : Nat.Prime 7)]
  norm_num
example : sequenceStartingAt 393 2 = 528 := by
  norm_num [sequenceStartingAt, nextTermFn, sumRelevantPrimeFactors, factors]
example : sequenceStartingAt 1 1 = 1 := by norm_num [sequenceStartingAt]

example : 393 ∈ sequenceSet 393 := ⟨1, by decide, by norm_num [sequenceStartingAt]⟩
example : 412 ∈ sequenceSet 412 := ⟨1, by decide, by norm_num [sequenceStartingAt]⟩
example (h : fiveOrbitsDisjoint) : ¬ ∃ m, m ∈ sequenceSet 393 ∧ m ∈ sequenceSet 412 := by
  rintro ⟨m, hm⟩
  have hd := h 393 412 (by simp) (by simp) (by decide)
  have : m ∈ (∅ : Set ℕ) := hd ▸ hm
  simp at this


private theorem orbitPositive (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    0 < sequenceStartingAt k n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa [sequenceStartingAt] using hk
    | succ n =>
      simp only [sequenceStartingAt, nextTermFn]
      omega
example : 0 ∉ sequenceSet 393 := by
  rintro ⟨n, hn, hzero⟩
  have hp := orbitPositive 393 n (by decide) hn
  omega
