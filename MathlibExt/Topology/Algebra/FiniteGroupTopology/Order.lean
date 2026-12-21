/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.FiniteGroupTopology.Kernel
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Maps.Strict.Group
import Mathlib.Tactic

/-!
# The order and the marked Hausdorff quotient
-/

public noncomputable section
open Set Filter Function Topology TopologicalSpace
namespace Topology.FiniteGroupTopology

variable {G : Type*} [Group G]

lemma part_le (N M : Normals G) : partition N ≤ partition M ↔ N ≤ M := by
  rw [← GroupTopology.toTopologicalSpace_le,le_iff_nhds]; simp only [part_filter,principal_mono]
  exact ⟨fun h => by
    change (N.val : Set G) ⊆ M.val; simpa only [cell_one] using h 1,fun h x _ hx =>
    (mem_leftCoset_iff x).mpr (h ((mem_leftCoset_iff x).mp hx))⟩

/-- **Group topologies on a fixed finite group are ordered exactly like its normal subgroups.**
The topology maps to the kernel of its separation homomorphism; the inverse pulls the discrete
quotient topology back to the group. A finer topology has a smaller kernel. This classifies
topologies on the fixed group, without identifying topologies related by an automorphism.

Source: The correspondence is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
The order isomorphism is derived here. -/
def order_chart [Finite G] : GroupTopology G ≃o Normals G where
  toFun := kernel
  invFun := partition
  left_inv := recover
  right_inv := kernel_partition
  map_rel_iff' := by
    intro T S; change kernel T ≤ kernel S ↔ T ≤ S; rw [← part_le,recover,recover]

lemma order_read [Finite G] (T : GroupTopology G) : order_chart T = kernel T := by rfl
lemma order_inverse [Finite G] (N : Normals G) : order_chart.symm N = partition N := by rfl

lemma count_topologies [Finite G] : Nat.card (GroupTopology G) = Nat.card (Normals G) :=
  Nat.card_congr order_chart.toEquiv

/-- **Quotienting a topological group by its separation kernel gives its Hausdorff quotient.**
For any topological group, the canonical algebraic isomorphism from the quotient by the
separation kernel to the Hausdorff quotient is a topological group isomorphism. It sends the
coset of each element to its canonical separation class.

Source: Derived here from the correspondence posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
-/
def hausdorff_chart [TopologicalSpace G] [IsTopologicalGroup G] :
    (G ⧸ (SeparationQuotient.mkMonoidHom : G →* SeparationQuotient G).ker) ≃ₜ*
      SeparationQuotient G := by
  let f : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  let e := QuotientGroup.quotientKerEquivOfSurjective f SeparationQuotient.surjective_mk
  have h : IsEmbedding e := f.isStrictMap_iff_isEmbedding_kerLift.mp
    SeparationQuotient.isQuotientMap_mk.isStrictMap
  exact { e with
    continuous_toFun := h.continuous
    continuous_invFun := e.toEquiv.continuous_symm_iff.mpr
      (h.isOpenEmbedding_of_surjective e.surjective).isOpenMap}

lemma hausdorff_read [TopologicalSpace G] [IsTopologicalGroup G] (x : G) :
    hausdorff_chart (QuotientGroup.mk x) = SeparationQuotient.mk x := by rfl

end Topology.FiniteGroupTopology
