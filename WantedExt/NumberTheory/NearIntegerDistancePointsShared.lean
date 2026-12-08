/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Near-integer distance configurations (Erdős Problems 465 and 466)

Shared definition for the `N(X, δ)` problems: the finite planar configurations in a closed disc of
radius `X` whose pairwise distances are all at distance at least `δ` from the nearest integer
(`MetaMathlibExt.distToNearestInt`). Erdős Problem 465 bounds their size from above, Erdős Problem
466 from below.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
public import MathlibExt.NumberTheory.NearIntegerDistancePointsSharedDefs

@[expose] public section

namespace MathlibExt.NumberTheory.NearIntegerDistancePointsShared

open MetaMathlibExt (distToNearestInt)

end MathlibExt.NumberTheory.NearIntegerDistancePointsShared
