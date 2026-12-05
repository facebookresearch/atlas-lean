/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.RemoveIrreducibleComponent

/-!
# Tests for removing an irreducible component
-/

@[expose] public section

namespace MathlibExtTest.Topology.RemoveIrreducibleComponent

/-- Some irreducible component can be removed keeping the rest connected. -/
example {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (hfin : (irreducibleComponents X).Finite) (hnt : (irreducibleComponents X).Nontrivial) :
    ∃ Z ∈ irreducibleComponents X, IsConnected (⋃₀ (irreducibleComponents X \ {Z})) :=
  exists_mem_irreducibleComponents_isConnected_sUnion_diff hfin hnt

end MathlibExtTest.Topology.RemoveIrreducibleComponent
