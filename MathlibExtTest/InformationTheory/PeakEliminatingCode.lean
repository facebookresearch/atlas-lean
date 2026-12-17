/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PeakEliminatingCode
meta import MathlibExt.InformationTheory.PeakEliminatingCode

open InformationTheory.PeakElimination

private def tickets : List (List Bool) := [[false, false], [true, true]]

-- Two adjacent heavy half-atoms share 1/2. Neither may claim it as an interior separator.
-- The atoms run from 0 to 1/2 and from 1/2 to 1, so they get different one-bit cell names.
#guard (tickets.map (encode tickets)) == [[true, false], [true, true]]

-- Exactly 1/2 for a length-one input is light, not heavy. An absent word is light as well.
#guard ((encode [[false], [true]] [true], encode tickets [false, true])) == ([false, true], [false, false, true])

-- A single sure atom of positive input length straddles the root midpoint, so its code is
-- just the heavy tag. The empty word can never be heavy (its threshold is one).
#guard ((encode [[true, false, true]] [true, false, true], encode [[]] [])) == ([true], [false])

-- N=2 slots, one equal ticket and one preceding ticket. The counters cover the scan,
-- two rounds of doubling plus the overflow check, and the descent into the right half.
#guard (encodeWithCost tickets [true, true]) == ([true, true], 10)

example (T : List (List Bool)) (x z : List Bool) (hxz : x ≠ z) : encode T x ≠ encode T z :=
  fun h ↦ hxz ((injective_length T).1 h)

-- Even an output with no preimage satisfies the pushforward probability bound.
example (T : List (List Bool)) (hT : T ≠ []) (y : List Bool) :
    (((T.map (encode T)).count y : ℚ) / T.length) ≤ 2 / 2 ^ y.length :=
  output_probability_le T hT y
