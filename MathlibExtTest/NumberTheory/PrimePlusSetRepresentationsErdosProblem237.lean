/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimePlusSetRepresentationsErdosProblem237

/-! # Tests of Erdős Problem 237: representations as a prime plus an element of a set -/

namespace MathlibExtTest.NumberTheory.PrimePlusSetRepresentationsErdosProblem237

open Filter MathlibExt.NumberTheory.PrimePlusSetRepresentationsErdosProblem237Wanted

-- At the bottom of the range there is no prime contribution, even from zero.
example : primePlusCount (Set.univ : Set ℕ) 0 = 0 := by
  simp [primePlusCount, Nat.not_prime_zero]

-- A finite test pins subtraction, the zero summand, and distinct representation counting.
example : primePlusCount ({0, 1} : Set ℕ) 3 = 2 := by
  have hset : {a ∈ ({0, 1} : Set ℕ) | a ≤ 3 ∧ (3 - a).Prime} =
      (({0, 1} : Finset ℕ) : Set ℕ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl) <;> decide
  rw [primePlusCount, hset, Set.ncard_coe_finset]
  decide

-- The theorem applies to every set with at least `log N` elements in `[1, N]`, such as `ℕ`.
example (M : ℕ) : ∃ᶠ n in atTop, M ≤ primePlusCount Set.univ n := by
  refine primePlusSetRepresentationsUnbounded_holds Set.univ
    ⟨1, one_pos, Eventually.of_forall fun N => ?_⟩ M
  rw [Set.univ_inter, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, one_mul,
    Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast hN)).trans (by linarith)

end MathlibExtTest.NumberTheory.PrimePlusSetRepresentationsErdosProblem237
