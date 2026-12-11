/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.Partition.OvercubicEightModSixteen
import all MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs

/-! # Sharpness of the modulus on the progression $576n+264$ -/

open MetaMathlibExt PowerSeries

-- At 264 and 66 the square correction terms vanish; the odd divisors 1, 3, 11 and 33
-- all have character +1. Thus the norm term is 8, not 0 modulo 16.
private lemma at_264 : overcubicTripleCount 264 ≡ 8 [ZMOD 16] := by
  have h := OvercubicEight.count_four 66 (by decide)
  have hχ : SumSquares.divChiNeg2Sum 264 = 4 := by decide +kernel
  have h₁ : ¬ IsSquare (264 : ℕ) := by decide +kernel
  have h₂ : ¬ IsSquare (66 : ℕ) := by decide +kernel
  norm_num [coeff_rescale, halfTheta, coeff_mk, hχ, h₁, h₂] at h
  exact h

example : (∀ n, overcubicTripleCount (576 * n + 264) ≡ 0 [ZMOD 8]) ∧
    ¬ ∀ n, overcubicTripleCount (576 * n + 264) ≡ 0 [ZMOD 16] := by
  refine ⟨fun n ↦ (overcubicTripleCount_congruences_eight_mod_sixteen_args n 0).2.1, fun h ↦ ?_⟩
  exact (by decide : ¬ (8 : ℤ) ≡ 0 [ZMOD 16]) (at_264.symm.trans (h 0))
