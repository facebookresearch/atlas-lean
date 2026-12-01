/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.FourCycleProjectivePlaneExtremal
import MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765

open Filter SimpleGraph
open scoped Topology

open MathlibExt.Combinatorics.SimpleGraph.FourCycleExtremalValuesWanted
open MathlibExt.GraphTheory.FourCycleExtremalAsymptoticErdosProblem765Wanted

-- The first prime order above 13 gives a 307-vertex sample with 2754 edges.
example : extremalNumber 307 (cycleGraph 4) = 2754 := by
  have hp : Nat.Prime 17 := by decide
  simpa only [show 17 ^ 2 + 17 + 1 = (307 : ℕ) by decide,
    show 17 * (17 + 1) ^ 2 / 2 = (2754 : ℕ) by decide] using
    extremalNumber_cycleGraph_four_projectivePlane_order 17 hp.isPrimePow (by decide)

-- A client can obtain the concrete ratio limit without unfolding the exported predicate.
example : Tendsto (fun n : ℕ =>
    (extremalNumber n (cycleGraph 4) : ℝ) / ((n : ℝ) ^ ((3 : ℝ) / 2) / 2))
    atTop (𝓝 1) :=
  fourCycleExtremalAsymptotic_iff_tendsto.mp fourCycleExtremalAsymptotic_holds
