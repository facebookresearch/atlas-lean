/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity

open MetaMathlibExt

-- Two pairs at different valuations, interleaved with each other and with a zero term.
example :
    let x : Fin 5 → ZMod (3 ^ 2) := ![1, 3, 2, 0, 6]
    ∃ a : Fin 5 → ZMod (3 ^ 2), (∀ j, IsUnit (a j)) ∧ ∑ j, a j * x j = 0 := by
  dsimp only
  apply unitWeightedZeroSum_of_even_nonDivisible Nat.prime_three
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  interval_cases i <;> decide

-- For a power of two, the valuation-zero fiber can be empty.
example :
    let x : Fin 2 → ZMod (2 ^ 3) := ![2, 6]
    ∃ a : Fin 2 → ZMod (2 ^ 3), (∀ j, IsUnit (a j)) ∧ ∑ j, a j * x j = 0 := by
  dsimp only
  apply unitWeightedZeroSum_of_even_nonDivisible Nat.prime_two
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  interval_cases i <;> decide

-- For exponent zero no parity assumptions are needed.
example (x : Fin 1 → ZMod (3 ^ 0)) :
    ∃ a : Fin 1 → ZMod (3 ^ 0), (∀ j, IsUnit (a j)) ∧ ∑ j, a j * x j = 0 :=
  unitWeightedZeroSum_of_even_nonDivisible Nat.prime_three x fun _ hi => by
    have := Finset.mem_Icc.mp hi
    omega

private def profile : Fin 5 → ZMod 4 := ![1, 2, 2, 2, 0]

-- Retain the unique entry `1`: modulo two the sum is `1` for any unit weights.
example : ∀ a : Fin 5 → (ZMod 4)ˣ,
    (∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), (a j : ZMod 4) * profile j).val % 2 = 1 := by
  decide

-- Omit `1`: each of the three copies of `2` contributes `2`, so the sum is `2` modulo four.
example : ∀ a : Fin 5 → (ZMod 4)ˣ,
    ∑ j ∈ ({1, 2, 3, 4} : Finset (Fin 5)), (a j : ZMod 4) * profile j = 2 := by
  decide

-- Swap the first and last entries and replace `1` by the unit multiple `3`.
private def permutedProfile : Fin 5 → ZMod 4 := ![0, 2, 2, 2, 3]

example : ¬ ∃ I : Finset (Fin 5), I.card = 4 ∧
    ∃ a : Fin 5 → ZMod 4, (∀ j ∈ I, IsUnit (a j)) ∧ ∑ j ∈ I, a j * permutedProfile j = 0 := by
  apply eExtremal_of_unitEquiv_profile (r := 2) (by decide) permutedProfile profile
  · decide
  · refine ⟨1, isUnit_one, (Equiv.swap 0 4 : Equiv.Perm (Fin 5)),
      fun j : Fin 5 => if j = 4 then (3 : ZMod 4) else 1, ?_, ?_⟩
    · decide
    · decide
