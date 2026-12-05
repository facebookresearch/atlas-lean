/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree

/-! # Tests for periods and integral averages at multiples of three -/

open MetaMathlibExt

private def step {m : ℕ} (x : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (x.2, 5 * x.2 - 4 * x.1)

-- The first four terms for `(P, Q) = (5, 4)` are `1, 5, 21, 85`.
-- The initial pair returns after three steps, but not after one or two.
example : Function.minimalPeriod (step (m := 3)) (0, 1) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply Function.minimalPeriod_eq_prime
  · decide
  · decide

-- For any initial pair, the sum of the first three terms is `27b - 24a`.
example (a b : ℤ) : (3 : ℤ) ∣ b + (5 * b - 4 * a) + (5 * (5 * b - 4 * a) - 4 * b) :=
  ⟨9 * b - 8 * a, by ring⟩

-- Modulo nine, three steps no longer suffice for this initial pair, but nine do.
example : (step (m := 9))^[3] (0, 1) ≠ (0, 1) ∧
    (step (m := 9))^[9] (0, 1) = (0, 1) := by decide

private def terms : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => 5 * terms (k + 1) - 4 * terms k

example : ∑ i ∈ Finset.Icc 1 9, terms i = 116505 := by decide
example : (9 : ℤ) ∣ 116505 := by decide

private def params : LucasSequenceParams := ⟨5, 4, by decide⟩

example (hnd : IsNondegenerateLucasPair 5 4) :
    IsLeast {x | 3 ∣ x ∧ x ∈ lucasAverageSet params} 3 ∧
    IsLeast {x | 3 ∣ x ∧ x ∈ lucasPeriodSet params} 3 ∧ lucasAllAveragesIntegral params 3 := by
  apply isLeast_lucasAverageSet_of_three_dvd params hnd 3 (by decide) (by decide)
  intro p hp hpd
  have hp3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hpd
  subst p
  decide
