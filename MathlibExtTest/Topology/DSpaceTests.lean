/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.DSpace
import Mathlib.Topology.DiscreteSubset

/-!
# Tests for D-spaces

* A discrete space is a D-space: the whole space is a closed discrete kernel.
-/

@[expose] public section

/-- A discrete space is a D-space, witnessed by the whole space as a closed
discrete kernel. -/
example (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    @TopologicalSpace.IsDSpace X inferInstance := by
  intro U hU
  exact ⟨Set.univ, isClosed_univ, IsDiscrete.univ,
    fun x => ⟨x, Set.mem_univ x, (hU x).2⟩⟩
