/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.Algebra.Group.Defs

/-!
# The Vietoris topology on closed subgroups

The `E`-topology on the closed subgroups of a topological group `G` is the Vietoris topology, with
subbasic open sets `{H | H ⊆ U}` and `{H | H ∩ U ≠ ∅}` for open `U`.
-/

@[expose] public section

namespace MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

/-- The `E`-topology (Vietoris topology) on the closed subgroups of `G`, with subbasic open sets
`{H | H ⊆ U}` and `{H | H ∩ U ≠ ∅}` for open `U`. -/
abbrev vietorisTopology (G : Type) [TopologicalSpace G] [Group G] :
    TopologicalSpace {H : Subgroup G // IsClosed (H : Set G)} :=
  TopologicalSpace.generateFrom
    ({S | ∃ U : Set G, IsOpen U ∧ S = {H | (H.1 : Set G) ⊆ U}} ∪
      {S | ∃ U : Set G, IsOpen U ∧ S = {H | ((H.1 : Set G) ∩ U).Nonempty}})

end MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted
