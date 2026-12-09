/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.OrientedIncidence
public import MathlibExt.Combinatorics.Graph.ArcNetwork
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.ComputerScience.IntegralMinCostFlow

@[expose] public section

open scoped BigOperators
open Matrix

namespace MathlibExt.Combinatorics.Graph.IntegralMinCostFlow

/-- Real vectors with zero net inflow at every vertex. -/
def IsCirculation {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (Δ : E → ℝ) : Prop :=
  (EndpointMapMultigraph.orientedIncidence head tail).mulVec Δ = 0

end MathlibExt.Combinatorics.Graph.IntegralMinCostFlow
