/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.ModEq
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKRegularPartitionCountFourNineThirtyTwoMulAddTwentyFive

/-!
# A positive instance of the `(4, 9)`-regular partition congruence

The congruence at `n = 1` gives divisibility by four at the positive index `57`.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Theorem 15 (`jis-2025-25.6.1-thm-15`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace RegularPartitionsLKRegularPartitionCountFourNineThirtyTwoMulAddTwentyFive

example : 4 ∣ MetaMathlibExt.regularPartitionCount 4 9 57 := by
  apply Nat.modEq_zero_iff_dvd.mp
  simpa using MetaMathlibExt.regularPartitionCount_four_nine_thirtyTwo_mul_add_twentyFive 1

end RegularPartitionsLKRegularPartitionCountFourNineThirtyTwoMulAddTwentyFive
end MathlibExtTest.Combinatorics.Enumerative.Partition
