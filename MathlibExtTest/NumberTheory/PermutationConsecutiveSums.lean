/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.NumberTheory.PermutationConsecutiveSums

/-! # Tests for distinct consecutive sums of permutations -/

open MathlibExt.NumberTheory.PermutationConsecutiveSumsErdosProblem34Wanted

private noncomputable def sample : Equiv.Perm (Fin 8) :=
  Equiv.ofBijective ![0, 7, 1, 6, 2, 5, 3, 4] (by
    constructor <;> simp only [Function.Injective, Function.Surjective] <;> decide)

private def endpoints : Fin 4 → Fin 8 × Fin 8 := ![(0, 4), (0, 6), (2, 4), (2, 6)]

-- For 1, 8, 2, 7, 3, 6, 4, 5 the four intervals sum to 21, 31, 12, and 22 respectively.
private theorem sample_sums (k : Fin 4) :
    ∑ i ∈ Finset.Icc (endpoints k).1 (endpoints k).2, ((sample i : ℕ) + 1) =
      (![21, 31, 12, 22] : Fin 4 → ℕ) k := by
  revert k
  decide

example : 4 ≤ consecutiveSumCount 8 sample := by
  change Fintype.card (Fin 4) ≤ consecutiveSumCount 8 sample
  apply le_consecutiveSumCount_of_injective sample endpoints (by decide)
  intro k l h
  exact (show ∀ i j : Fin 4, (![21, 31, 12, 22] : Fin 4 → ℕ) i =
    (![21, 31, 12, 22] : Fin 4 → ℕ) j → i = j by decide) k l
    ((sample_sums k).symm.trans (h.trans (sample_sums l)))

example : ¬ consecutiveSumCountLittleO := consecutiveSumCountLittleO_refuted
