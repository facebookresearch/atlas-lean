/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.MeanDistinctQueriesLeaves

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech StatMech.OSSS

example (T : DecisionTree (Fin 5)) (h : queryLeafCount T = 4) :
    (𝔼 x : ConfigSpace (Fin 5), ((T.queried x).card:ℝ)) * Real.log 2 ≤ Real.log 4 := by
  simpa [h] using mean_distinct_queries_le_log_leaves T

example : queryLeafCount (.node () (.leaf true) (.node () (.leaf false) (.leaf true))) = 3 := rfl
