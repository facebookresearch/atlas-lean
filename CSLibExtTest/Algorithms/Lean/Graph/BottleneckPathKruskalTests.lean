/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.BottleneckPathKruskal
meta import CSLibExt.Algorithms.Lean.Graph.BottleneckPathKruskal
meta import CSLibExt.Algorithms.Lean.Graph.Kruskal
meta import CSLibExt.Algorithms.Lean.Graph.BreadthFirstSearch.Parents.Internal
meta import Batteries.Data.UnionFind.Basic

open Cslib.Algorithms.Lean.Kruskal

/-! # Ranked Kruskal path traversal -/

-- The direct edge is worse in bottleneck order. Vertices 3 and 4 form a separate component.
private def separated : Graph 5 :=
  ⟨[⟨0, 2, 9⟩, ⟨0, 1, 3⟩, ⟨1, 2, 3⟩, ⟨3, 4, 0⟩]⟩

#guard (rankedKruskalPath separated 0 2).ret == some [0, 1, 2]
#guard (rankedKruskalPath separated 2 0).ret == some [2, 1, 0]
#guard (rankedKruskalPath separated 0 4).ret == none
#guard (rankedKruskalPath separated 4 4).ret == some [4]

-- A self-loop and an out-of-range edge cannot be used to construct the path.
private def withInvalid : Graph 3 := ⟨[⟨0, 7, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨1, 2, 2⟩]⟩

#guard (rankedKruskalPath withInvalid 0 2).ret == some [0, 1, 2]
