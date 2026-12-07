/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RookParityFour

namespace MetaMathlibExt

-- Check every residue in the first period covered by the theorem.
example : List.map (fun n ↦ maxRookPartitionCount 4 n % 2) [17, 18, 19, 20, 21, 22, 23, 24] =
    [1, 1, 1, 0, 1, 0, 1, 1] := by
  simp only [List.map_cons, List.map_nil]
  rw [maxRookPartitionCount_four_mod_two 17 (by decide),
    maxRookPartitionCount_four_mod_two 18 (by decide),
    maxRookPartitionCount_four_mod_two 19 (by decide),
    maxRookPartitionCount_four_mod_two 20 (by decide),
    maxRookPartitionCount_four_mod_two 21 (by decide),
    maxRookPartitionCount_four_mod_two 22 (by decide),
    maxRookPartitionCount_four_mod_two 23 (by decide),
    maxRookPartitionCount_four_mod_two 24 (by decide)]
  decide

end MetaMathlibExt
