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

-- For `σ : G` and open subgroups with `V ⊆ σ U σ⁻¹`, conjugation sends `a ∈ A^U` to `σ a ∈ A^V`.
example {G : Type} [Group G] [TopologicalSpace G] (A : TopRep ℤ G) {U V : OpenSubgroup G}
    (σ : G) (hUV : (V : Subgroup G) ≤ (U : Subgroup G).map (MulAut.conj σ).toMonoidHom)
    (a : LevelInvariants A U) :
    (show subgroupInvariants A (V : Subgroup G) from LevelInvariants.conj A σ hUV a).val =
      A.ρ σ (show subgroupInvariants A (U : Subgroup G) from a).val :=
  subgroupInvariantsConj_apply A σ hUV a

-- The image of conjugation is invariant under `V`: for `v ∈ V`, `v (σ a) = σ a`.
example {G : Type} [Group G] [TopologicalSpace G] (A : TopRep ℤ G) {U V : OpenSubgroup G}
    (σ : G) (hUV : (V : Subgroup G) ≤ (U : Subgroup G).map (MulAut.conj σ).toMonoidHom)
    (a : LevelInvariants A U) {v : G} (hv : v ∈ V) :
    A.ρ v (A.ρ σ (show subgroupInvariants A (U : Subgroup G) from a).val) =
      A.ρ σ (show subgroupInvariants A (U : Subgroup G) from a).val := by
  rw [← subgroupInvariantsConj_apply A σ hUV a]
  exact (mem_subgroupInvariants A _).1 (LevelInvariants.conj A σ hUV a).2 v hv
