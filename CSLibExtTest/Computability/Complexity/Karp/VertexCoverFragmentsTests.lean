/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.VertexCoverFragments
public meta import CSLibExt.Computability.Complexity.Karp.VertexCoverFragments

/-! Tests for the fragment matrices of vertex-cover instances and the map computing them. -/

namespace Cslib.Complexity.Karp.VertexCoverFragmentsTests

open Cslib.Complexity.Karp.VertexCoverFragments MetaMathlibExt.BitstringEncoding

-- The two rows of the pair `(0, 2)` on three vertices.
#guard fragRow 3 0 2 false = [0, 2, 0]
#guard fragRow 3 0 2 true = [0, 2, 1]

-- The path `0 - 1` on three vertices: pairs `(0, 2), (0, 1), (1, 2)`, only `(0, 1)` set.
#guard fragRows 3 [false, true, false] = [[0, 0, 2], [0, 1, 2]]
-- The triangle: two rows per edge, in pair order.
#guard (fragRows 3 [true, true, true]).length = 6
#guard fragInstance 1 3 [false, true, false] = ((3, [[0, 0, 2], [0, 1, 2]], 1), [1, 1, 1])

-- A valid instance is sent to the canonical encoding of its fragment instance.
#guard fragMap (encodeKG 1 3 [false, true, false]) =
  bitEncode (fragInstance 1 3 [false, true, false])
#guard fragMap (encodeKG 0 2 [true]) = bitEncode (fragInstance 0 2 [true])
#guard fragMap (encodeKG 0 0 []) = bitEncode (fragInstance 0 0 [])
-- `k > n`, a wrong number of pair bits, and unparsable strings go to the empty string.
#guard fragMap (encodeKG 3 2 [true]) = []
#guard fragMap (encodeKG 1 3 [true, true]) = []
#guard fragMap (encodeKG 1 3 [true, true, true, false]) = []
#guard fragMap [true, true, false] = []
#guard fragMap [] = []

-- The bits the machine writes are the inner frames of the encoded rows.
#guard rowsOut 3 [false, true, false] = dbl (dbl (bitEncode (fragRows 3 [false, true, false])))
#guard walkF (encodeKG 1 3 [false, true, false]) = true :: rowsOut 3 [false, true, false]
#guard walkF (encodeKG 3 2 [true]) = [false]

end Cslib.Complexity.Karp.VertexCoverFragmentsTests
