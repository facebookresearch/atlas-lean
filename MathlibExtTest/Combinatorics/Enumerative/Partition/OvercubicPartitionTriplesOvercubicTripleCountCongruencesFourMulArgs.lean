/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesFourMulArgs

/-!
# Tests for overcubic partition triple congruences at multiples of four

Each of the seven congruences is specialized at positive parameters and converted
to divisibility.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar,
*Divisibility Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80,
Theorem 5, eqs. (18)-(24).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesFourMulArgs

open MetaMathlibExt

example : (16 : ℤ) ∣ overcubicTripleCount 60 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).1
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

example : (16 : ℤ) ∣ overcubicTripleCount 52 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).2.1
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

example : (8 : ℤ) ∣ overcubicTripleCount 120 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).2.2.1
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

example : (8 : ℤ) ∣ overcubicTripleCount 984 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).2.2.2.1
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

example : (8 : ℤ) ∣ overcubicTripleCount 5400 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).2.2.2.2.1
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

example : (8 : ℤ) ∣ overcubicTripleCount 8856 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).2.2.2.2.2.1
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

example : (8 : ℤ) ∣ overcubicTripleCount 35429400 := by
  have h := (overcubicTripleCount_congruences_four_mul_args 1 1).2.2.2.2.2.2
  exact Int.modEq_zero_iff_dvd.mp (by simpa using h)

end MathlibExtTest.Combinatorics.Enumerative.Partition.OvercubicPartitionTriplesOvercubicTripleCountCongruencesFourMulArgs
