/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetInverse
public import Mathlib.GroupTheory.GroupExtension.Basic
import all
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetFactorization

/-!
# The split extension of first-order Cartesian automorphisms

Smooth body extraction is a group homomorphism to the opposite group of smooth Cartesian
permutations. Its kernel is the coefficient-fixed identity-body subgroup, and ordinary tensor
pullback splits it. The resulting semidirect product uses native conjugation by the thickening.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {d : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]

/-- Smooth permutations of Cartesian space form a subgroup of its native permutation group. -/
abbrev smoothCartesianPerm (d : ℕ) : Subgroup (Equiv.Perm E(d)) where
  carrier := {g | ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm}
  one_mem' := ⟨contDiff_id, contDiff_id⟩
  mul_mem' := fun hg hh ↦ ⟨hg.1.comp hh.1, hh.2.comp hg.2⟩
  inv_mem' := fun hg ↦ ⟨hg.2, hg.1⟩

/-- The native subgroup of algebra automorphisms fixing the coefficient inclusion. -/
abbrev coefficientFixedAutSubgroup (d : ℕ) (W : Type*) [CommRing W] [Algebra ℝ W] :
    Subgroup (F(d, W) ≃ₐ[ℝ] F(d, W)) where
  carrier := {u | u.toAlgHom.comp Algebra.TensorProduct.includeRight =
    Algebra.TensorProduct.includeRight}
  one_mem' := AlgHom.id_comp _
  mul_mem' := by
    intro u v hu hv
    have hp := (coefficientFixedAutProduct (⟨u, hu⟩ : CoefficientFixedAut d W) ⟨v, hv⟩).property
    rwa [coefficientFixedAutProduct_val] at hp
  inv_mem' := by
    intro u hu
    have hp := (coefficientFixedAutInverse (⟨u, hu⟩ : CoefficientFixedAut d W)).property
    rwa [coefficientFixedAutInverse_val] at hp

local notation "G" => (smoothCartesianPerm d)ᵐᵒᵖ
local notation "P" => coefficientFixedAutSubgroup d W
local notation "B(" g ")" => smoothBodyTensorEquiv (W := W) (Subtype.val g)
  (And.left (Subtype.property g)) (And.right (Subtype.property g))

private theorem smooth_trans_op (g h : G) :
    smoothCartesianEquivTrans g.unop h.unop = (g * h).unop := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  rw [smoothCartesianEquivTrans_apply]
  rfl

variable (α : W →ₐ[ℝ] ℝ) [Finite ι] (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

/-- The literal extracted body is a homomorphism into the opposite smooth permutation group. -/
def cartesianBodyHom : P →* G :=
  MonoidHom.mk' (fun u : P ↦ MulOpposite.op (coefficientFixedAutBody α basis hα u)) fun u v ↦ by
    let f := coefficientFixedAutFactorEquiv (d := d) α basis hα
    let p : G := MulOpposite.op (f u).1
    let q : G := MulOpposite.op (f v).1
    have hp : coefficientFixedAutProduct u v = (u * v : P) :=
      Subtype.ext (coefficientFixedAutProduct_val u v)
    rw [← hp]
    change MulOpposite.op ((f (coefficientFixedAutProduct u v)).1) = p * q
    have hm := coefficientFixedAutFactorEquiv_product α basis hα u v
    dsimp only at hm
    rw [hm]
    change MulOpposite.op (smoothCartesianEquivTrans p.unop q.unop) = p * q
    rw [smooth_trans_op, MulOpposite.op_unop]

/-- The projection reads the same smooth equivalence as the body–offset factorization. -/
theorem cartesianBodyHom_unop (u : P) : (cartesianBodyHom α basis hα u).unop =
    (coefficientFixedAutFactorEquiv α basis hα u).1 := by rfl

omit [Finite ι] in
/-- The section uses ordinary tensor pullback and leaves the coefficient factor fixed. -/
def cartesianBodySection : G →* P :=
  MonoidHom.mk' (fun g : G ↦ coefficientFixedAutOfFactors α g.unop 1) fun g h ↦ by
    apply Subtype.ext
    change (coefficientFixedAutOfFactors α (g * h).unop 1).val =
      (coefficientFixedAutOfFactors α g.unop 1).val * (coefficientFixedAutOfFactors α h.unop 1).val
    rw [← smooth_trans_op g h, coefficientFixedAutOfFactors_val, coefficientFixedAutOfFactors_val,
      coefficientFixedAutOfFactors_val, smoothBodyTensorEquiv_trans]
    simp only [Subgroup.coe_one, one_mul]

omit [Finite ι] in
/-- The section's underlying equivalence is the actual thickening, with no offset. -/
theorem cartesianBodySection_val (g : G) : (cartesianBodySection α g).val = B(g.unop) := by
  change (coefficientFixedAutOfFactors α g.unop 1).val = _
  rw [coefficientFixedAutOfFactors_val, Subgroup.coe_one, one_mul]

/-- The body homomorphism retracts ordinary thickening. -/
theorem cartesianBodyHom_section (g : G) :
    cartesianBodyHom α basis hα (cartesianBodySection α g) = g := by
  apply MulOpposite.unop_injective
  rw [cartesianBodyHom_unop]
  change (coefficientFixedAutFactorEquiv α basis hα
    (coefficientFixedAutOfFactors α g.unop 1)).1 = g.unop
  rw [← coefficientFixedAutFactorEquiv_symm_apply α basis hα, Equiv.apply_symm_apply]

omit [Finite ι] in
private theorem identityBody_le_coeffFixed :
    identityBodyAut α d ≤ coefficientFixedAutSubgroup d W :=
  fun u hu ↦ ((mem_identityBodyAut α u).mp hu).1

omit [Finite ι] in
/-- The inclusion of the identity-body subgroup into the coefficient-fixed automorphisms. -/
def cartesianIdentityBodyInclusion : identityBodyAut α d →* P :=
  Subgroup.inclusion (identityBody_le_coeffFixed α)

omit [Finite ι] in
/-- Inclusion leaves the underlying native algebra automorphism unchanged. -/
@[simp]
theorem cartesianIdentityBodyInclusion_val (v : identityBodyAut α d) :
    (cartesianIdentityBodyInclusion α v).val = v.val := by rfl

/-- Membership in the kernel is exactly membership in the existing identity-body subgroup. -/
theorem cartesianBodyHom_mem_ker (u : P) : u ∈ (cartesianBodyHom α basis hα).ker ↔
    u.val ∈ identityBodyAut α d := by
  rw [MonoidHom.mem_ker, mem_identityBodyAut]
  have hu : u.val.toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := u.property
  simp only [hu, true_and]
  rw [augmentation_comp_eq_self_iff_familyBody_eq_id α basis hα ⟨u.val.toAlgHom, hu⟩]
  constructor
  · intro he
    have hp := congrArg MulOpposite.unop he
    funext x
    exact congrArg (fun g : smoothCartesianPerm d ↦ g.val x) hp
  · intro he
    apply MulOpposite.unop_injective
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change (coefficientFixedAutBody α basis hα u).val x = x
    rw [coefficientFixedAutBody_apply, he]
    rfl

/-- The sequence of actual groups is short exact. -/
def cartesianBodyExtension : GroupExtension (identityBodyAut α d) P G where
  inl := cartesianIdentityBodyInclusion α
  rightHom := cartesianBodyHom α basis hα
  inl_injective := by
    intro v w he
    apply Subtype.ext
    exact congrArg (fun u : P ↦ u.val) he
  range_inl_eq_ker_rightHom := by
    ext u
    rw [cartesianBodyHom_mem_ker]
    constructor
    · rintro ⟨v, rfl⟩
      exact v.property
    · intro hu
      exact ⟨⟨u.val, hu⟩, Subtype.ext rfl⟩
  rightHom_surjective := fun g ↦ ⟨cartesianBodySection α g, cartesianBodyHom_section α basis hα g⟩

/-- Ordinary tensor pullback supplies a native splitting of the extension. -/
def cartesianBodySplitting : (cartesianBodyExtension (d := d) α basis hα).Splitting where
  __ := cartesianBodySection α
  rightInverse_rightHom := cartesianBodyHom_section α basis hα

/-- The action of the splitting is the already computed native conjugation. -/
theorem cartesianBodySplitting_conjAct (g : G) (v : identityBodyAut α d) :
    (cartesianBodySplitting α basis hα).conjAct g v =
      identityBodyConj α g.unop.val g.unop.property.1 g.unop.property.2 v := by
  apply Subtype.ext
  have hc := congrArg Subtype.val ((cartesianBodyExtension α basis hα).inl_conjAct_comm
    (e := cartesianBodySection α g) (n := v))
  change ((cartesianBodySplitting α basis hα).conjAct g v).val =
    (cartesianBodySection α g).val * v.val * (cartesianBodySection α g).val⁻¹ at hc
  rwa [cartesianBodySection_val, ← identityBodyConj_val α] at hc

/-- Mathlib's native semidirect product for the split extension is the actual automorphism group. -/
def cartesianBodySemidirectEquiv :
    (identityBodyAut α d ⋊[(cartesianBodySplitting α basis hα).conjAct] G) ≃* P :=
  (cartesianBodySplitting α basis hα).semidirectProductMulEquiv

/-- Native semidirect reassembly is the offset automorphism after ordinary thickening. -/
theorem cartesianBodySemidirectEquiv_apply_val
    (z : identityBodyAut α d ⋊[(cartesianBodySplitting α basis hα).conjAct] G) :
    (cartesianBodySemidirectEquiv α basis hα z).val = z.left.val * B(z.right.unop) := by
  change z.left.val * (cartesianBodySection α z.right).val = _
  rw [cartesianBodySection_val]

end SyntheticDifferentialGeometry.Cahiers
