/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Identity
import Mathlib.Tactic

/-!
# Detecting extensions and continuity at the open subgroup
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.OpenSubgroupExtension

variable {H G : Type*} [Group H] [Group G] [t : TopologicalSpace H] [IsTopologicalGroup H]

lemma filter_iff (i : H →* G) (inj : Injective i) (T : GroupTopology G) :
    Extends i T ↔ @nhds G T.1 1 = map i (𝓝 1) := by
  let _ := T.toTopologicalSpace; have : IsTopologicalGroup G := T.toIsTopologicalGroup
  constructor
  · intro e; have emb : IsOpenEmbedding i := e; simpa using (emb.map_nhds_eq 1).symm
  · intro eq
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_of_tendsto_nhds_one i eq.ge) inj
      (IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr eq.le)

/-- **Preserving one whole identity basis detects the open-subgroup extension.**
Given an injective homomorphism of an independently topologized group into a topological group,
its image is open and the induced topology is the prescribed one exactly when the images of
one prescribed neighborhood basis at the identity are themselves a basis at the ambient identity.
Merely sending each basis member to a neighborhood is not the basis condition.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
-/
theorem basis_iff (i : H →* G) (inj : Injective i) (T : GroupTopology G)
    {ι : Type*} {p : ι → Prop} {U : ι → Set H} (h : (𝓝 1).HasBasis p U) :
    Extends i T ↔ (@nhds G T.1 1).HasBasis p (fun j => i '' U j) := by
  rw [filter_iff i inj]; exact ⟨fun e => e ▸ h.map i,fun b => b.eq_of_same_basis (h.map i)⟩

/-- **Continuity into a topological monoid is detected on a prescribed open subgroup.**
If the topology on the source group extends the prescribed topology on a subgroup with open
image, a homomorphism from the source to any topological monoid is continuous exactly when
its restriction to that subgroup is continuous. The subgroup need not generate the ambient group.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
-/
theorem restrict_iff {K : Type*} [Monoid K] [TopologicalSpace K] [ContinuousMul K]
    (i : H →* G) (T : GroupTopology G) (e : Extends i T) (f : G →* K) :
    Continuous[T.1,inferInstance] f ↔ Continuous (f.comp i) := by
  let _ := T.toTopologicalSpace; have : IsTopologicalGroup G := T.toIsTopologicalGroup
  have emb : IsOpenEmbedding i := e
  constructor
  · intro h; exact h.comp emb.continuous
  · intro h; apply continuous_of_tendsto_nhds_one f
    rw [(filter_iff i emb.injective T).mp e,tendsto_map'_iff]
    change Tendsto (f.comp i) (𝓝 1) (𝓝 1)
    simpa only [ContinuousAt,map_one] using h.continuousAt (x := 1)

end Topology.OpenSubgroupExtension
