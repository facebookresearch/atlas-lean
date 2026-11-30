/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.LevelCompactModule

open TopRep

#check @TopRep.LevelCompactStructure
#check @TopRep.LevelCompactStructure.isClosedEmbedding_inclusion
#check @TopRep.coe_subgroupInvariants_eq_invariants_restrict

-- For open subgroups `V ⊆ U`, the structure's topology of `A^U` is induced from that of `A^V`.
example {G : Type} [Group G] [TopologicalSpace G] (A : TopRep ℤ G)
    (S : LevelCompactStructure A) {U V : OpenSubgroup G} (hVU : (V : Subgroup G) ≤ U) :
    letI := S.topology U
    letI := S.topology V
    Topology.IsInducing (LevelInvariants.inclusion A hVU) := by
  let := S.topology U
  let := S.topology V
  exact (S.isClosedEmbedding_inclusion hVU).isInducing
