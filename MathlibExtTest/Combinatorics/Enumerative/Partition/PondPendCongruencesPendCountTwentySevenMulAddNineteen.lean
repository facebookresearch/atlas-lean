/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
import Mathlib.Tactic.Ring

/-!
# Tests for the PEND congruence modulo three

The congruence at 46 and divisibility at 73 exercise positive values of the progression parameter.
The 3-dissection of `f_1 f_2` is exercised with its subtracted terms moved to the left side.

## References

James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace PondPendCongruencesPendCountTwentySevenMulAddNineteen

open MetaMathlibExt PowerSeries

example : pendCount 46 ≡ 0 [MOD 3] := by
  simpa using pendCount_twentySeven_mul_add_nineteen 1

example : 3 ∣ pendCount 73 := by
  rw [← Nat.modEq_zero_iff_dvd]
  simpa using pendCount_twentySeven_mul_add_nineteen 2

example :
    qEulerProduct 1 * qEulerProduct 2 * qEulerProduct 3 * qEulerProduct 6 * qEulerProduct 9 ^ 2 *
          qEulerProduct 18 ^ 2
        + X * qEulerProduct 3 * qEulerProduct 6 * qEulerProduct 9 ^ 3 * qEulerProduct 18 ^ 3
        + 2 * X ^ 2 * qEulerProduct 3 ^ 2 * qEulerProduct 18 ^ 6 =
      qEulerProduct 6 ^ 2 * qEulerProduct 9 ^ 6 := by
  rw [f1_f2_dissection]
  ring

end PondPendCongruencesPendCountTwentySevenMulAddNineteen
end MathlibExtTest.Combinatorics.Enumerative.Partition
