/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Bioinformatics.BitVectorDeltaEditDistance
meta import Domains.Biology.Bioinformatics.BitVectorDeltaEditDistance

/-! # Endpoint and boundary tests for read-window verification -/

open Bioinformatics.ReadVerification

-- An exact copy elsewhere in the reference is not a hit for this seed occurrence.
#guard verifyWindow "ab".toList "zzababzzab".toList 3 0 == []
#guard verifyWindow "ab".toList "zzababzzab".toList 8 0 == [10]

-- A deletion shortens a hit; an insertion lengthens it. Ends are exclusive, not last indices.
#guard verifyWindow "abc".toList "zzac".toList 2 1 == [4]
#guard verifyWindow "abc".toList "zzabxc".toList 2 1 == [4, 5, 6]

-- Clip the left and right bounds independently, and don't scan a window past the reference.
#guard verifyWindow "abc".toList "abc".toList 0 1 == [2, 3]
#guard verifyWindow "ac".toList "ca".toList 5 1 == []

-- Every positive local endpoint qualifies if the whole read can be deleted.
#guard verifyWindow "abc".toList "xyz".toList 0 3 == [1, 2, 3]
