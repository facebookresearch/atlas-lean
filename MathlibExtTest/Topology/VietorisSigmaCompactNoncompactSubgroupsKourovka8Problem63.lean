/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63

/-!
# Tests of the Vietoris topology on closed subgroups

For open `U`, the closed subgroups contained in `U` and those meeting `U` form open sets.
-/

namespace MathlibExtTest.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63

open MathlibExt.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63Wanted

example (G : Type) [TopologicalSpace G] [Group G] {U : Set G} (hU : IsOpen U) :
    @IsOpen _ (vietorisTopology G) {H | (H.1 : Set G) ⊆ U} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

example (G : Type) [TopologicalSpace G] [Group G] {U : Set G} (hU : IsOpen U) :
    @IsOpen _ (vietorisTopology G) {H | ((H.1 : Set G) ∩ U).Nonempty} :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, hU, rfl⟩)

end MathlibExtTest.Topology.VietorisSigmaCompactNoncompactSubgroupsKourovka8Problem63
