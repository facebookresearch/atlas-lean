/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.FiniteGroupTopology.Cosets
public import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Tactic

/-!
# Recovering the finite group topology from its separation kernel
-/

public noncomputable section
open Set Filter Function Topology TopologicalSpace
namespace Topology.FiniteGroupTopology

variable {G : Type*} [Group G]

/-- **Kernel of a group topology.** The kernel of the quotient homomorphism from $G$ to its
separation quotient for $T$, a normal subgroup. -/
def kernel (T : GroupTopology G) : Normals G := by
  let _ := T.toTopologicalSpace; have : IsTopologicalGroup G := T.toIsTopologicalGroup
  let f : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  exact ⟨f.ker,inferInstance⟩

lemma mem_kernel (T : GroupTopology G) (x : G) : x ∈ (kernel T).val ↔ @Inseparable G T.1 x 1 := by
  let _ := T.1; have : IsTopologicalGroup G := T.2
  exact SeparationQuotient.mk_eq_mk

lemma same_label (T : GroupTopology G) (x y : G) : y ∈ cell (kernel T).val x ↔
    @Inseparable G T.1 y x := by
  let _ := T.1; have : IsTopologicalGroup G := T.2
  let f : G →* SeparationQuotient G := SeparationQuotient.mkMonoidHom
  rw [mem_leftCoset_iff]; change f (x⁻¹*y) = 1 ↔ _
  rw [map_mul,map_inv,inv_mul_eq_one]; exact eq_comm.trans SeparationQuotient.mk_eq_mk

lemma kernel_partition (N : Normals G) : kernel (partition N) = N := by
  apply Subtype.ext; ext x; rw [mem_kernel]
  let _ := (partition N).1
  let _ : TopologicalSpace (G ⧸ N.val) := ⊥
  have : DiscreteTopology (G ⧸ N.val) := ⟨rfl⟩
  have ind : IsInducing (QuotientGroup.mk : G → G ⧸ N.val) := ⟨rfl⟩
  rw [← ind.inseparable_iff,inseparable_iff_eq]
  let _ := N.property; exact QuotientGroup.eq_one_iff x

/-- **Discrete separation labels.** The separation quotient of $G$ for $T$ is discrete. -/
@[expose]
def DiscreteLabels (T : GroupTopology G) := letI := T.1; DiscreteTopology (SeparationQuotient G)

lemma labels_iff_open (T : GroupTopology G) : DiscreteLabels T ↔ IsOpen[T.1] (kernel T).val := by
  let _ := T.1; have : IsTopologicalGroup G := T.2
  change DiscreteTopology (SeparationQuotient G) ↔ _
  rw [discreteTopology_iff_isOpen_singleton_one,
    ← SeparationQuotient.isQuotientMap_mk.isOpen_preimage]
  rfl

lemma filter_of_labels (T : GroupTopology G) (d : DiscreteLabels T) (x : G) :
    @nhds G T.1 x = 𝓟 (cell (kernel T).val x) := by
  let _ := T.1; have : IsTopologicalGroup G := T.2
  have : DiscreteTopology (SeparationQuotient G) := d
  rw [SeparationQuotient.isInducing_mk.nhds_eq_comap,nhds_discrete,comap_pure]
  congr 1; ext y; exact SeparationQuotient.mk_eq_mk.trans (same_label T x y).symm

lemma finite_labels [Finite G] (T : GroupTopology G) : DiscreteLabels T := by
  let _ := T.1; have : IsTopologicalGroup G := T.2
  have : Finite (SeparationQuotient G) := Finite.of_surjective _ SeparationQuotient.surjective_mk
  exact (inferInstance : DiscreteTopology (SeparationQuotient G))

lemma finite_filter [Finite G] (T : GroupTopology G) (x : G) :
    @nhds G T.1 x = 𝓟 (cell (kernel T).val x) := filter_of_labels T (finite_labels T) x

/-- **A group topology has discrete Hausdorff quotient exactly when its separation kernel is open.**
On an arbitrary topological group the pullback of the discrete quotient topology by its
separation kernel recovers the original topology if and only if the kernel is open. This
condition is equivalent to discreteness of the Hausdorff quotient, not of the original group.

Source: Derived here to delimit the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
-/
theorem boundary_iff (T : GroupTopology G) : partition (kernel T) = T ↔
    IsOpen[T.1] (kernel T).val := by
  constructor
  · intro e; have h := ((coset_basis (kernel T)).2 1).2
    rw [cell_one,e] at h; exact h
  · intro h; apply GroupTopology.toTopologicalSpace_injective; apply TopologicalSpace.ext_nhds
    intro x; rw [part_filter,filter_of_labels T ((labels_iff_open T).mpr h)]

lemma kernel_closure (T : GroupTopology G) : (kernel T).val.carrier = @closure G T.1 {1} := by
  let _ := T.1; have : IsTopologicalGroup G := T.2
  ext x; change x ∈ (kernel T).val ↔ _; rw [mem_kernel,← specializes_iff_mem_closure]
  exact (Iff.intro Inseparable.symm Inseparable.symm).trans specializes_iff_inseparable.symm

/-- **A finite topological group is obtained by pulling back its discrete Hausdorff quotient.**
The kernel of the canonical separation homomorphism is a normal subgroup. On a finite group the
original topology is exactly the pullback of the discrete topology on the quotient by this
kernel.

Source: The finite-group correspondence is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
The marked formulation uses the separation homomorphism. -/
theorem recover [Finite G] (T : GroupTopology G) : partition (kernel T) = T := by
  exact (boundary_iff T).mpr ((labels_iff_open T).mp (finite_labels T))

end Topology.FiniteGroupTopology
