/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapDiameter
public import MathlibExtTest.Combinatorics.RotationMapConnectedGap

@[expose] public section

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MathlibExtTest.Combinatorics.RotationMapConnectedGap

namespace MathlibExtTest.Combinatorics.RotationMapDiameter

/-- Walks of every length `m` with `(15/16)^m · 2 < 1`, here `m = 11`, join every two vertices. -/
example : ∃ ls : List Bool, ls.length = 11 ∧ edgeWithLoops.walkEnd 0 ls = 1 :=
  exists_walk_of_isNDLambdaGraph edgeWithLoops_isNDLambdaGraph
    (by simp only [Fintype.card_fin]; norm_num) 0 1

end MathlibExtTest.Combinatorics.RotationMapDiameter
