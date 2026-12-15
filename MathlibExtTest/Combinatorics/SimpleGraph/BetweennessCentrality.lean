/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse
import MathlibExt.Combinatorics.SimpleGraph.BetweennessCentrality

/-! # Examples of betweenness centrality -/

open SimpleGraph

-- The middle vertex lies on the unique shortest path between the endpoints.
example : (pathGraph 3).betweennessCentrality 1 = 1 := by decide +kernel

-- Excluding endpoint occurrences gives zero at a leaf.
example : (pathGraph 3).betweennessCentrality 0 = 0 := by decide +kernel

-- Exactly one of the two shortest walks between 1 and 3 visits 0.
example : (cycleGraph 4).betweennessCentrality 0 = 1 / 2 := by decide +kernel

-- Isolating vertex 3 contributes zero for pairs that meet it, without changing the pair {0, 2}.
example : ((pathGraph 4).deleteIncidenceSet 3).betweennessCentrality 1 = 1 := by decide +kernel

-- The sole eligible pair is disconnected.
example : (⊥ : SimpleGraph (Fin 3)).betweennessCentrality 1 = 0 := by decide +kernel
