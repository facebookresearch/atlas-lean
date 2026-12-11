/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.LargeAlphabetNoiseIsolation
import Mathlib.Tactic

/-! # Two ternary repetition words: adversarial substitutions and symmetric noise -/

namespace MathlibExt.InformationTheory.LargeAlphabetNoiseIsolationTest
open LargeAlphabetNoiseIsolation Finset Matrix
open MathlibExt.Probability.Combinatorics.RandomSubset

private def C : Finset (Fin 2 → Fin 3) := {fun _ ↦ 0, fun _ ↦ 1}

-- For a single changed position, choosing the competing symbol causes ambiguity, but the
-- third symbol leaves the transmitted word isolated. Both are possible on the very same mask.
example : decode C 1 (replaceAt (fun _ ↦ 0) {0} (fun _ ↦ 0)) = none ∧
    decode C 1 (replaceAt (fun _ ↦ 0) {0} (fun _ ↦ 1)) = some (fun _ ↦ 0) := by decide

-- For either message the four equally likely replacement tables have 0, 2 or 4 failures
-- as the mask weight is 0, 1 or 2. This is an exact conditional count, including ties.
private theorem exact_count : ∀ c ∈ C, ∀ z : Fin 2 → Bool,
    (univ.filter fun v : Fin 2 → Fin 2 ↦ decode C 1 (replaceAt c (supp z) v) ≠ some c).card =
      2 * (supp z).card := by decide

-- Weighting those counts by the actual iid mask law gives block error p for every message.
-- In particular, it is 1/4 rather than certainty when the crossover is 1/4.
example (p : unitInterval) : ∀ c ∈ C,
    ((channel p c).toOuterMeasure {y | decode C 1 y ≠ some c}).toReal = (p : ℝ) := by
  intro c hc; rw [mixture]
  change (∑ z : Fin 2 → Bool, (randomSubsetLaw _).real {z} *
    ((univ.filter fun v : Fin 2 → Fin 2 ↦ decode C 1 (replaceAt c (supp z) v) ≠ some c).card : ℝ)
      / 2 ^ 2) = _
  simp_rw [exact_count c hc, randomSubsetLaw_real_singleton]
  have hall : (univ : Finset (Fin 2 → Bool)) =
      {![false,false], ![false,true], ![true,false], ![true,true]} := by decide
  have h00 : (supp ![false,false]).card = 0 := by decide
  have h01 : (supp ![false,true]).card = 1 := by decide
  have h10 : (supp ![true,false]).card = 1 := by decide
  have h11 : (supp ![true,true]).card = 2 := by decide
  rw [hall]; simp [Fin.prod_univ_two, sum_insert, h00, h01, h10, h11]; ring

end MathlibExt.InformationTheory.LargeAlphabetNoiseIsolationTest
