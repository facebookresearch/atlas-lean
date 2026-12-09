/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AbsoluteMaximalSetsOfLanes
public import MathlibExt.Combinatorics.Enumerative.LonelyMarriageableSinglesLimits
public import MathlibExt.Combinatorics.Enumerative.LonelyMarriageableStrictGrowth
public import MathlibExt.Combinatorics.Enumerative.LonelySinglesLowerBound
public import MathlibExt.Combinatorics.Enumerative.NoncrossingBlockSingletonCounts
public import MathlibExt.Combinatorics.Enumerative.RestrictedMaximalSetsOfLanes
public import MathlibExt.Combinatorics.Enumerative.LonelyMarriageableSinglesMarriageableSinglesCountGeSum

/-!
# Lonely singles and marriageable singles partitions (statements)

This module re-exports the proved statement, and any definitions that moved with it, from
`MathlibExt.Combinatorics.Enumerative.LonelyMarriageableSinglesMarriageableSinglesCountGeSum`,
along with its other imports. The statement is from Julien Rouyer and Alain Ninet, *Two New
Integer Sequences Related to Crossroads and Catalan Numbers*, Journal of Integer Sequences 28
(2025), Article 25.1.1.

Noncrossing partitions of `[n]` are `NoncrossingPartition n` (partitions of `Fin n`). A
noncrossing partition is a *marriageable singles* partition if two of its singleton blocks can be
merged with the result still noncrossing, and a *lonely singles* partition otherwise; `M_n` and
`L_n` count them.

For the road-intersection statements, a standard road intersection of size `n` has entries
`E_1, …, E_n` and exits `X_1, …, X_n` alternating clockwise on a circle; the lane `E_iX_j` is the
pair `(i, j) : Fin n × Fin n`, and its endpoints sit at the circle positions `2i` (entry) and
`2j + 1` (exit) (zero-based).
-/
