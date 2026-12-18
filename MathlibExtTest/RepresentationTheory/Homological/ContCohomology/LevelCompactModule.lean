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

#check @TopRep.subgroupInvariantsNorm
#check @TopRep.LevelInvariants.norm
#check @TopRep.LevelCompactStructure.continuous_norm

-- The norm map sends `a ∈ A^V` to an element of `A^U`: for `u ∈ U`, `u (N_{U/V} a) = N_{U/V} a`.
example {G : Type} [Group G] (A : TopRep ℤ G) {U V : Subgroup G} [(V.subgroupOf U).FiniteIndex]
    (a : subgroupInvariants A V) {u : G} (hu : u ∈ U) :
    A.ρ u (subgroupInvariantsNorm A U V a) = subgroupInvariantsNorm A U V a :=
  (mem_subgroupInvariants A _).1 (subgroupInvariantsNorm A U V a).2 u hu

-- The norm map is the sum of the translates of `a` over the left cosets of `V ∩ U` in `U`.
example {G : Type} [Group G] (A : TopRep ℤ G) {U V : Subgroup G} [(V.subgroupOf U).FiniteIndex]
    (a : subgroupInvariants A V) :
    letI : Fintype (U ⧸ V.subgroupOf U) := Fintype.ofFinite _
    (subgroupInvariantsNorm A U V a : A) =
      ∑ q : U ⧸ V.subgroupOf U, A.ρ ((Quotient.out q : U) : G) a :=
  coe_subgroupInvariantsNorm A U V a

-- For open subgroups `V ⊆ U` with `V` of finite index in `U`, composing the norm map with the
-- inclusion `A^U → A^W` of an open subgroup `W ⊆ U` is continuous.
example {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : TopRep ℤ G)
    (S : LevelCompactStructure A) {U V W : OpenSubgroup G} (hVU : (V : Subgroup G) ≤ U)
    (hWU : (W : Subgroup G) ≤ U) [((V : Subgroup G).subgroupOf U).FiniteIndex] :
    letI := S.topology V
    letI := S.topology W
    Continuous (fun a ↦ LevelInvariants.inclusion A hWU (LevelInvariants.norm A U V a)) := by
  let := S.topology U
  let := S.topology V
  let := S.topology W
  exact (S.isClosedEmbedding_inclusion hWU).continuous.comp (S.continuous_norm hVU)
