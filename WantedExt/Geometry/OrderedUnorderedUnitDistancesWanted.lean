/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Prod
public import MathlibExt.Geometry.Metric

/-! # Ordered and unordered unit-distance counts -/

@[expose] public section

namespace WantedExt.Geometry.OrderedUnorderedUnitDistancesWanted

open Classical in
/-- The number of ordered unit-distance pairs in a finite set of points in the Euclidean
plane is twice its number of unordered unit-distance pairs, including for empty sets and
singletons.

Sources: the mathlib Community, [mathlib4](https://github.com/leanprover-community/mathlib4),
`SimpleGraph.dart_card_eq_twice_card_edges` and `SimpleGraph.two_mul_card_edgeFinset`, for the
two orientations of each edge; [Atlas](https://github.com/facebookresearch/atlas-lean),
`distanceMultiplicity` and `unitDistNum`, for the unordered count. -/
public theorem_wanted ordered_unit_distance_count (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ((P.product P).filter fun pair => dist pair.1 pair.2 = 1).card = 2 * unitDistNum P

end WantedExt.Geometry.OrderedUnorderedUnitDistancesWanted
