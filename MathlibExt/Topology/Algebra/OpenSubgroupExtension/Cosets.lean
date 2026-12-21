/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.GroupTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Tactic

/-!
# The forced topology on a group containing a prescribed open subgroup
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.OpenSubgroupExtension

variable {H G : Type*} [Group H] [Group G] [t : TopologicalSpace H] [IsTopologicalGroup H]

/-- **Translated chart.** The map $h\mapsto g\,i(h)$ from $H$ onto the left coset $g\,i(H)$. -/
@[expose]
def chart (i : H →* G) (g : G) (h : H) := g * i h

/-- **Coset topology.** The finest topology on $G$ making every translated chart `chart i g`
continuous, that is, the supremum over $g$ of the topologies coinduced from $H$. -/
abbrev cosetTopology (i : H →* G) : TopologicalSpace G :=
  ⨆ g : G, TopologicalSpace.coinduced (chart i g) t

omit [IsTopologicalGroup H] in
lemma open_test (i : H →* G) (U : Set G) : IsOpen[cosetTopology i] U ↔
    ∀ g, IsOpen (chart i g ⁻¹' U) :=
  isOpen_iSup_iff

lemma chart_embed (i : H →* G) (inj : Injective i) (g : G) :
    @IsOpenEmbedding H G t (cosetTopology i) (chart i g) := by
  let _ := cosetTopology i
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨continuous_def.mpr (fun U h => (open_test i U).mp h g),
    fun _ _ h => inj (mul_left_cancel h),?_⟩
  intro U op; apply (open_test i _).mpr; intro k
  by_cases meet : ∃ b : H, g*i b = k
  · obtain ⟨b,rfl⟩ := meet
    have eq : chart i (g*i b) ⁻¹' (chart i g '' U) = (b * ·) ⁻¹' U := by
      ext h; constructor
      · rintro ⟨u,hu,e⟩; change g*i u = g*i b*i h at e
        rw [mul_assoc,← map_mul] at e; change b*h ∈ U; rwa [← inj (mul_left_cancel e)]
      · intro hmem; exact ⟨b*h,hmem,by simp [chart,mul_assoc]⟩
    rw [eq]; exact op.preimage (continuous_const.mul continuous_id)
  · have eq : chart i k ⁻¹' (chart i g '' U) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; rintro h ⟨u,_,e⟩; apply meet
      refine ⟨u*h⁻¹,?_⟩; change g*i u = k*i h at e
      rw [map_mul,map_inv,← mul_assoc,e,mul_inv_cancel_right]
    rw [eq]; exact isOpen_empty

lemma include_embed (i : H →* G) (inj : Injective i) :
    @IsOpenEmbedding H G t (cosetTopology i) i := by
  rw [show (i : H → G) = chart i 1 from funext (fun h => (one_mul (i h)).symm)]
  exact chart_embed i inj 1

lemma neighborhood (i : H →* G) (inj : Injective i) (g : G) :
    @nhds G (cosetTopology i) g = map (chart i g) (𝓝 1) := by
  let _ := cosetTopology i
  simpa [chart] using ((chart_embed i inj g).map_nhds_eq 1).symm

lemma identity_filter (i : H →* G) (inj : Injective i) :
    @nhds G (cosetTopology i) 1 = map i (𝓝 1) := by
  let _ := cosetTopology i
  simpa using ((include_embed i inj).map_nhds_eq 1).symm

omit [IsTopologicalGroup H] in
/-- **A prescribed open subgroup determines the ambient group topology uniquely.**
For an injective homomorphism from a topological group into a group, any group topology making
the homomorphism an open embedding has the same open sets: a set is open exactly when its
preimage along every left translate of the homomorphism is open in the prescribed domain.

Source: Derived here for the abelian topology-extension problem posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28, Problem 28.1x, printed p. 151.
-/
theorem forced (i : H →* G) (T : GroupTopology G) (emb : @IsOpenEmbedding H G t T.1 i) :
    T.toTopologicalSpace = cosetTopology i := by
  let _ := T.toTopologicalSpace; have : IsTopologicalGroup G := T.toIsTopologicalGroup
  apply TopologicalSpace.ext; funext U; apply propext; rw [open_test]; constructor
  · intro op g; exact op.preimage (continuous_const.mul emb.continuous)
  · intro h; apply isOpen_iff_forall_mem_open.mpr; intro g hg
    have ch : IsOpenEmbedding (chart i g) := (Homeomorph.mulLeft g).isOpenEmbedding.comp emb
    use chart i g '' (chart i g ⁻¹' U),image_preimage_subset ..,ch.isOpenMap _ (h g)
    exact ⟨1,by simpa [chart] using hg,by simp [chart]⟩

end Topology.OpenSubgroupExtension
