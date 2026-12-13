/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.FiniteGroupTopology.Order
import Mathlib.Tactic

/-!
# Mapping properties of normal-coset topologies
-/

public noncomputable section
open Set Filter Function Topology TopologicalSpace
namespace Topology.FiniteGroupTopology

variable {G H : Type*} [Group G] [Group H]

lemma map_test (N : Normals G) (M : Normals H) (f : G → H) :
    Continuous[(partition N).1,(partition M).1] f ↔
    ∀ x y, x⁻¹*y ∈ N.val → (f x)⁻¹*f y ∈ M.val := by
  let _ := (partition N).1; let _ := (partition M).1
  simp only [continuous_iff_continuousAt,ContinuousAt,part_filter,tendsto_principal_principal]
  simp only [cell,mem_leftCoset_iff,SetLike.mem_coe]

/-- **Continuity of a homomorphism between finite topological groups is a kernel inclusion.**
A group homomorphism is continuous exactly when it sends the separation kernel of the source
into that of the target. It is the actual homomorphism that is tested, not just an abstract
isomorphism between their Hausdorff quotient groups.

Source: Derived here from the finite-group correspondence posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27, Problem 27.18x, printed p. 149. -/
theorem hom_iff [Finite G] [Finite H] (T : GroupTopology G) (S : GroupTopology H) (f : G →* H) :
    Continuous[T.1,S.1] f ↔ (kernel T).val ≤ (kernel S).val.comap f := by
  conv_lhs => rw [← recover T,← recover S,map_test]
  constructor
  · intro h x hx; simpa using h 1 x (by simpa using hx)
  · intro h x y hx; simpa using (show f (x⁻¹*y) ∈ (kernel S).val from h hx)

lemma equiv_test [Finite G] [Finite H] (T : GroupTopology G) (S : GroupTopology H) (e : G ≃* H) :
    Continuous[T.1,S.1] e ∧ Continuous[S.1,T.1] e.symm ↔
      (kernel T).val.map e.toMonoidHom = (kernel S).val := by
  change Continuous[T.1,S.1] e.toMonoidHom ∧ Continuous[S.1,T.1] e.symm.toMonoidHom ↔ _
  rw [hom_iff,hom_iff]; constructor
  · rintro ⟨h,k⟩; apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr h); intro y hy
    exact ⟨e.symm y,k hy,e.apply_symm_apply _⟩
  · intro h; refine ⟨Subgroup.map_le_iff_le_comap.mp h.le,?_⟩; intro y hy
    rw [← h] at hy; obtain ⟨x,hx,rfl⟩ := hy; simpa using hx

/-- **Finite topological group isomorphisms are exactly the kernel-preserving group isomorphisms.**
Two finite topological groups are isomorphic as topological groups exactly when there is a group
isomorphism of their underlying groups carrying the source separation kernel onto the target
separation kernel. On a fixed group, this tests the automorphism orbit, not equality of kernels.

Source: Derived here from the correspondence posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§27, Problem 27.18x, printed p. 149. -/
theorem group_iso_iff [Finite G] [Finite H] (T : GroupTopology G) (S : GroupTopology H) :
    (letI := T.1; letI := S.1; Nonempty (G ≃ₜ* H)) ↔
    ∃ e : G ≃* H, (kernel T).val.map e.toMonoidHom = (kernel S).val := by
  let _ := T.1; let _ := S.1
  constructor
  · rintro ⟨e⟩; exact ⟨e.toMulEquiv,(equiv_test T S _).mp ⟨e.continuous,e.symm.continuous⟩⟩
  · rintro ⟨e,h⟩; obtain ⟨a,b⟩ := (equiv_test T S e).mpr h
    exact ⟨{e with continuous_toFun := a, continuous_invFun := b}⟩

end Topology.FiniteGroupTopology
