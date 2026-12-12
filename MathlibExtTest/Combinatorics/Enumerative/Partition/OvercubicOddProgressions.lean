/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.Partition.OvercubicOddProgressions
import all MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesFourMulArgs
import all MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesTwoModFourArgs

/-! # The modulus can be doubled on one odd progression but not on another -/

open MetaMathlibExt PowerSeries

-- The four odd divisors 1, 3, 11, 33 all contribute +1. Neither square correction
-- contributes at 33, so the signed norm coefficient is −8 modulo sixteen.
private lemma at_thirty_three : overcubicTripleCount 33 ≡ 8 [ZMOD 16] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
  have h := congrArg (coeff 33) series_mod_sixteen
  have hχ : SumSquares.divChiNeg2Sum 33 = 4 := by decide +kernel
  have hs : ¬ IsSquare (33 : ℕ) := by decide +kernel
  simp only [map_add, coeff_ofNat_mul, coeff_map, Int.coe_castRingHom,
    OvercubicOdd.signed_one 33 (by decide), norm_coeff 33 (by decide), hχ,
    coeff_expand_of_not_dvd 4 (by decide) _ (by decide : ¬ 4 ∣ 33), coeff_rescale, halfTheta,
    coeff_mk, ite_eq_right hs] at h
  norm_num at h
  simpa only [overcubicTripleCount, Int.cast_ofNat] using
    h.trans (by decide : (-8 : ZMod 16) = 8)

example : (∀ n, overcubicTripleCount (8 * n + 5) ≡ 0 [ZMOD 16]) ∧
    (∀ n, overcubicTripleCount (72 * n + 33) ≡ 0 [ZMOD 8]) ∧
    ¬ ∀ n, overcubicTripleCount (72 * n + 33) ≡ 0 [ZMOD 16] := by
  refine ⟨fun n ↦ count_zero_of_no_norm _ (no_norm_five_seven _ (Or.inl (by omega))),
    fun n ↦ (overcubicTripleCount_congruences_odd_args n 0).2.2.1, fun h ↦ ?_⟩
  exact (by decide : ¬ (8 : ℤ) ≡ 0 [ZMOD 16]) (at_thirty_three.symm.trans (h 0))
