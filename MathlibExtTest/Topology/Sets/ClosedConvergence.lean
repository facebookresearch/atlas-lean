/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Sets.ClosedConvergence

/-!
# Tests for the topology of closed convergence

The subsets missing a fixed compact set form an open set of the topology of closed convergence.
-/

open Topology

/-- For compact `K`, the subsets disjoint from `K` form an open set. -/
private theorem isOpen_disjoint_of_isCompact {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) :
    IsOpen[MathlibExt.Topology.closedConvergenceTopology Y] {F : Set Y | Disjoint F K} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨K, hK, rfl⟩)
