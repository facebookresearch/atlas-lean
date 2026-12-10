/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.EvenOddCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedResiduePartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedLargePartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedMinimumPartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedResidueClassCompositions
public import MathlibExt.Combinatorics.Enumerative.Partition.FranklinPartitionIdentity
public import MathlibExt.Combinatorics.Enumerative.Partition.NyirendaDistinctPartsModOdd
public import MathlibExt.Combinatorics.Enumerative.Partition.NyirendaDistinctPartsModFour
public import MathlibExt.Combinatorics.Enumerative.Partition.LegendreDistinctParts
public import MathlibExt.Combinatorics.Enumerative.SignedResidueClassLargePartCompositions

namespace MetaMathlibExt

@[expose] public section

/-! A composition or partition is even (odd) if its number of parts is even
(odd). Compositions are Mathlib's `Composition`, partitions are
`Nat.Partition`, and partitions into distinct parts are
`Nat.Partition.distincts`. -/

end

end MetaMathlibExt
