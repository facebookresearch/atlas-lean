/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.GroupTopology
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic

/-!
# Group topologies pulled back from discrete quotient groups
-/

public noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped Pointwise
namespace Topology.FiniteGroupTopology

variable {G : Type*} [Group G]

/-- **Normal subgroups.** The subgroups of $G$ that are normal, as a subtype. -/
abbrev Normals (G : Type*) [Group G] := {N : Subgroup G // N.Normal}

/-- **Partition topology of a normal subgroup.** The group topology on $G$ pulled back from the
discrete topology on $G/N$ along the quotient map. -/
@[expose]
def partition (N : Normals G) : GroupTopology G := by
  let _ := N.property
  let _ : TopologicalSpace (G ⧸ N.val) := ⊥
  have : DiscreteTopology (G ⧸ N.val) := ⟨rfl⟩
  exact ⟨_,isTopologicalGroup_induced (QuotientGroup.mk' N.val)⟩

/-- **Left coset as a set.** The set $xN$. -/
abbrev cell (N : Subgroup G) (x : G) : Set G := x • (N : Set G)

lemma cell_fiber (N : Subgroup G) (x : G) : cell N x =
    (QuotientGroup.mk : G → G ⧸ N) ⁻¹' {QuotientGroup.mk x} :=
  (QuotientGroup.eq_class_eq_leftCoset N x).symm

lemma cell_one (N : Subgroup G) : cell N 1 = (N : Set G) := by ext; simp [cell]

lemma part_filter (N : Normals G) (x : G) : @nhds G (partition N).1 x = 𝓟 (cell N.val x) := by
  let _ : TopologicalSpace (G ⧸ N.val) := ⊥
  have : DiscreteTopology (G ⧸ N.val) := ⟨rfl⟩
  change @nhds G (induced (QuotientGroup.mk : G → G ⧸ N.val) ⊥) x = _
  rw [nhds_induced,nhds_discrete,comap_pure,cell_fiber]

lemma open_iff (N : Normals G) (U : Set G) : IsOpen[(partition N).1] U ↔
    ∀ x ∈ U, cell N.val x ⊆ U := by
  let _ := (partition N).1
  simp only [isOpen_iff_mem_nhds,part_filter,mem_principal]

/-- **Cosets of a normal subgroup form a clopen basis when its quotient is made discrete.**
Pull the discrete group topology on a quotient group back along the quotient homomorphism.
Its smallest neighborhood of each point is the left coset through that point. These cosets are
both open and closed and form a basis, with no finiteness assumption in this direction.

Source: The finite-group correspondence and its coset basis are posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §27, Problem 27.18x, printed p. 149.
The pullback for arbitrary groups is derived here. -/
theorem coset_basis (N : Normals G) : letI := (partition N).1
    IsTopologicalBasis (range (cell N.val)) ∧ ∀ x, IsClopen (cell N.val x) := by
  let _ := (partition N).1
  let _ : TopologicalSpace (G ⧸ N.val) := ⊥
  have : DiscreteTopology (G ⧸ N.val) := ⟨rfl⟩
  have c : Continuous (QuotientGroup.mk : G → G ⧸ N.val) := continuous_induced_dom
  have cl (x : G) : IsClopen (cell N.val x) := by
    rw [cell_fiber]; exact (isClopen_discrete _).preimage c
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (by rintro _ ⟨x,rfl⟩; exact (cl x).2) ?_,cl⟩
  intro x U hx op
  exact ⟨_,mem_range_self _,by simp [cell,mem_leftCoset_iff],(open_iff N U).mp op x hx⟩

end Topology.FiniteGroupTopology
