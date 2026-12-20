/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstJointParityWitnessesForPartitionLengths
meta import MathlibExt.NumberTheory.FirstJointParityWitnessesForPartitionLengths

#print axioms MetaMathlibExt.first_joint_parity_witnesses_for_partition_lengths_in_four_progressions

open MetaMathlibExt.MurtyLengthMoments

-- The five partitions of 4, as nonincreasing lists.
example : parts 4 4 = [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] := by decide +kernel

example : (parts 4 4).length = 5 := by decide +kernel

-- The lengths 1, 2, 2, 3, 4 give S = 12 and B = 0 + 1 + 1 + 3 + 6 = 11.
example : statistics 4 = (5, 12, 11) := by decide +kernel

-- The lengths 1, 2, 2, 3, 3, 4, 5 give S = 20 and B = 0 + 1 + 1 + 3 + 3 + 6 + 10 = 24.
example : statistics 5 = (7, 20, 24) := by decide +kernel

-- `pattern` uses a parity helper private to its module, so it is checked by evaluation.
#guard pattern 4 == (true, false, true)
#guard pattern 5 == (true, false, false)
