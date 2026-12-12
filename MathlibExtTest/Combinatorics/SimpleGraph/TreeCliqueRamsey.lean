/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TreeCliqueRamsey

open SimpleGraph

-- A four-vertex path against a triangle has threshold seven, not six.
example : graphPairRamsey (pathGraph 4) (completeGraph (Fin 3)) = 7 := by
  simpa using (isTree_pathGraph_add_one 3).graphPairRamsey_completeGraph 3 (by decide)

-- The formula also covers each singleton boundary.
example : graphPairRamsey (pathGraph 1) (completeGraph (Fin 5)) = 1 := by
  simpa using (isTree_pathGraph_add_one 0).graphPairRamsey_completeGraph 5 (by decide)

example {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    graphPairRamsey T (completeGraph (Fin 1)) = 1 := by
  simpa using hT.graphPairRamsey_completeGraph 1 (by decide)

-- The tree copy need not be induced: the two endpoints of the path are adjacent in the triangle.
example : (pathGraph 3).IsContained (completeGraph (Fin 3)) := by
  apply (isTree_pathGraph_add_one 2).isContained_of_minDegree
  simp [completeGraph_eq_top, minDegree_top]
