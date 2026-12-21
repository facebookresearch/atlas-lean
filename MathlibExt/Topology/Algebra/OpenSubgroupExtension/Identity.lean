/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Cosets
import Mathlib.Tactic

/-!
# The identity filter and conjugation
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.OpenSubgroupExtension

variable {H G : Type*} [Group H] [Group G] [t : TopologicalSpace H] [IsTopologicalGroup H]

/-- **Compatibility with conjugation.** For every $g\in G$, conjugation $x\mapsto gxg^{-1}$ maps
the image under $i$ of the identity neighborhood filter of $H$ into itself, as a filter limit. -/
@[expose]
def Compatible (i : H →* G) := ∀ g : G,
  Tendsto (fun x : G => g*x*g⁻¹) (map i (𝓝 1)) (map i (𝓝 1))

lemma group_law (i : H →* G) (inj : Injective i) :
    @IsTopologicalGroup G (cosetTopology i) _ ↔ Compatible i := by
  let _ := cosetTopology i
  constructor
  · intro law g
    rw [← identity_filter i inj]
    have c : Continuous (fun x : G => g*x*g⁻¹) := by fun_prop
    simpa [ContinuousAt] using c.continuousAt (x := 1)
  · intro comp; apply IsTopologicalGroup.of_nhds_one
    · rw [identity_filter i inj,prod_map_map_eq,tendsto_map'_iff]
      have hm : Tendsto (fun p : H × H => p.1*p.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
        simpa only [ContinuousAt,← nhds_prod_eq,mul_one] using
          continuous_mul.continuousAt (x := ((1:H),1))
      simpa [Function.comp_def,uncurry] using (tendsto_map.comp hm :
        Tendsto (i ∘ (fun p : H × H => p.1*p.2)) _ _)
    · rw [identity_filter i inj,tendsto_map'_iff]
      have hv : Tendsto (Inv.inv : H → H) (𝓝 1) (𝓝 1) := by
        simpa [ContinuousAt] using continuous_inv.continuousAt (x := (1 : H))
      simpa [Function.comp_def] using (tendsto_map.comp hv : Tendsto (i ∘ Inv.inv) _ _)
    · intro g; rw [neighborhood i inj g,identity_filter i inj,map_map]; rfl
    · intro g; rw [identity_filter i inj]; exact comp g

/-- **Extension of the topology of $H$.** The map $i$ is an open embedding from $H$, with its
given topology, into $G$ with the group topology $T$. -/
@[expose]
def Extends (i : H →* G) (T : GroupTopology G) := @IsOpenEmbedding H G t T.1 i

lemma exists_iff (i : H →* G) (inj : Injective i) : (∃ T, Extends i T) ↔ Compatible i := by
  constructor
  · rintro ⟨T,e⟩; have h := T.toIsTopologicalGroup; rw [forced i T e] at h
    exact (group_law i inj).mp h
  · intro h; exact ⟨⟨cosetTopology i,(group_law i inj).mpr h⟩,include_embed i inj⟩

omit [IsTopologicalGroup H] in
lemma unique_extension (i : H →* G) {T S : GroupTopology G} (h : Extends i T) (k : Extends i S) :
    T = S := GroupTopology.toTopologicalSpace_injective ((forced i T h).trans (forced i S k).symm)

omit [IsTopologicalGroup H] in
/-- **An extendible open subgroup topology is the coinduced group topology.**
Suppose an injective homomorphism identifies its topological group domain with an open subgroup
of a group equipped with a group topology. That topology is the finest group topology making
the homomorphism continuous. Continuity alone does not assert that the image is open.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
-/
theorem coinduced_eq (i : H →* G) (T : GroupTopology G) (e : Extends i T) :
    GroupTopology.coinduced i = T := by
  apply le_antisymm
  · let _ := T.toTopologicalSpace
    exact sInf_le (continuous_iff_coinduced_le.mp (show IsOpenEmbedding i from e).continuous)
  · apply GroupTopology.toTopologicalSpace_le.mp
    rw [forced i T e]; intro U op; apply (open_test i U).mpr; intro g
    let S := GroupTopology.coinduced i
    let _ := S.toTopologicalSpace; have : IsTopologicalGroup G := S.toIsTopologicalGroup
    exact op.preimage (continuous_const.mul (GroupTopology.coinduced_continuous i))

end Topology.OpenSubgroupExtension
