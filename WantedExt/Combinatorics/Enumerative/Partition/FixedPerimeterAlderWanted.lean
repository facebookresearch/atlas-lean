/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterArmLegEquality
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterDistinctArmLeg
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterDistinctMonotone
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueArmLeg
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterResidueArmLeg
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderIdentity
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderDegenerate
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterPMResidueMonotone
public import MathlibExt.Combinatorics.Enumerative.Partition.FixedPerimeterAlderReverse

/-!
# Alder-type inequalities for fixed perimeter partitions

Statements from Ling Chen, Isabelle Hernandez, Zain Shields, and Holly Swisher, *Analogues of
Alder-Type Partition Inequalities for Fixed Perimeter Partitions*, INTEGERS 24 (2024),
Article A102 (arXiv:2406.07655).

A partition is a multiset of positive parts; its perimeter is `α + λ - 1`, with `α` the largest
part and `λ` the number of parts (Section 1 of the paper). The paper's `h_d^(a)`, `f_d^(a)` and
`ℓ_d^(a)` are `perimeterDistinctCount`, `perimeterResidueCount` and `perimeterPMResidueCount`;
their refinements by largest part `α = m` and number of parts `λ = k` carry the suffix `ArmLeg`.
-/

namespace MetaMathlibExt

@[expose] public section




end

end MetaMathlibExt
