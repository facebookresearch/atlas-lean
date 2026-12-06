/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFirstOrderInverseOverBody
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# First-order Cartesian automorphisms over the identity

The subgroup of coefficient-fixed Cartesian algebra automorphisms over the identity body
is the additive group of coordinate offsets in the tensor augmentation ideal, when the
coefficient augmentation ideal is square-zero. Multiplication is native composition of
algebra equivalences, with the right-hand map applied first.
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
variable (α : W →ₐ[ℝ] ℝ)
local notation "K(" d ")" => RingHom.ker (AlgHom.toRingHom (familyAugmentation α d))

private local instance tensorCommRing (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing

private theorem pullback_id : smoothPullback (id : E(d) → E(d)) contDiff_id = AlgHom.id ℝ S(d) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext z
  rw [smoothPullback_apply]
  rfl

/-- The subgroup of native algebra automorphisms fixing the coefficient inclusion and
preserving the augmentation to the ordinary smooth algebra. -/
def identityBodyAut (d : ℕ) : Subgroup (F(d, W) ≃ₐ[ℝ] F(d, W)) where
  carrier := {u | u.toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight ∧
    (familyAugmentation α d).comp u.toAlgHom = familyAugmentation α d}
  one_mem' := ⟨AlgHom.id_comp _, AlgHom.comp_id _⟩
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    constructor
    · change (u.toAlgHom.comp v.toAlgHom).comp _ = _
      rw [AlgHom.comp_assoc, hv, hu]
    · change (familyAugmentation α d).comp (u.toAlgHom.comp v.toAlgHom) = _
      rw [← AlgHom.comp_assoc, hu', hv']
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    constructor
    · apply AlgHom.ext
      intro w
      apply u.injective
      change u (u.symm (Algebra.TensorProduct.includeRight w)) =
        u (Algebra.TensorProduct.includeRight w)
      rw [u.apply_symm_apply]
      exact (AlgHom.congr_fun hu w).symm
    · apply AlgHom.ext
      intro t
      have ht := AlgHom.congr_fun hu' (u.symm t)
      change familyAugmentation α d (u (u.symm t)) = familyAugmentation α d (u.symm t) at ht
      rw [u.apply_symm_apply] at ht
      exact ht.symm

/-- Membership records the two literal equations on underlying algebra maps. -/
theorem mem_identityBodyAut (u : F(d, W) ≃ₐ[ℝ] F(d, W)) : u ∈ identityBodyAut α d ↔
    u.toAlgHom.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight ∧
      (familyAugmentation α d).comp u.toAlgHom = familyAugmentation α d := Iff.rfl

variable [Finite ι] (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

/-- For a coefficient-fixed map, preserving augmentation is equivalent to having the
literal extracted body equal to the identity. -/
theorem augmentation_comp_eq_self_iff_familyBody_eq_id (φ : CoefficientFixedMap d d W) :
    (familyAugmentation α d).comp φ.val = familyAugmentation α d ↔
      familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα φ) = id := by
  constructor
  · intro h
    funext x
    apply WithLp.ofLp_injective 2
    funext i
    change familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα φ) x i = x i
    rw [familyBody_apply, coefficientFixedCoordinateEquiv_apply, ← familyAugmentation_apply]
    have hi := AlgHom.congr_fun h (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W))
    simp only [AlgHom.comp_apply] at hi
    rw [hi, familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul, map_one, smul_eq_mul,
      mul_one]
    change (x - 0) i = x i
    rw [sub_zero]
  · intro h
    have hs := familyAugmentation_comp_coefficientFixedMap α basis 1 hα φ
    dsimp only at hs
    rw [show smoothPullback (familyBody α (coefficientFixedCoordinateEquiv basis α 1 hα φ))
          (contDiff_familyBody _ _) = AlgHom.id ℝ S(d) by
      apply AlgHom.ext
      intro f
      apply Subtype.ext
      funext x
      rw [smoothPullback_apply, h]
      rfl, AlgHom.id_comp] at hs
    exact hs

private abbrev IdFiber := CoefficientFixedBodyFiber α (id : E(d) → E(d)) contDiff_id

private def autFiber (u : identityBodyAut α d) : IdFiber (d := d) α :=
  ⟨⟨u.val.toAlgHom, ((mem_identityBodyAut α u.val).mp u.property).1⟩, by
    rw [pullback_id, AlgHom.id_comp]
    exact ((mem_identityBodyAut α u.val).mp u.property).2⟩

private def fiberAut (φ : IdFiber (d := d) α) : identityBodyAut α d := by
  let ψ := firstOrderInverseOverBody α hα contDiff_id contDiff_id basis φ
  let e := AlgEquiv.ofAlgHom φ.val.val ψ.val.val
    (comp_firstOrderInverseOverBody α hα contDiff_id contDiff_id basis φ (fun _ ↦ rfl))
    (firstOrderInverseOverBody_comp α hα contDiff_id contDiff_id basis φ
      (fun _ ↦ rfl) (fun _ ↦ rfl))
  refine ⟨e, (mem_identityBodyAut α e).mpr ⟨φ.val.property, ?_⟩⟩
  exact φ.property.trans (by rw [pullback_id, AlgHom.id_comp])

private theorem fiberAut_toAlgHom (φ : IdFiber (d := d) α) :
    (fiberAut α basis hα φ).val.toAlgHom = φ.val.val := by
  unfold fiberAut
  rw [AlgEquiv.toAlgHom_ofAlgHom]

private theorem autFiber_mul (u v : identityBodyAut α d) :
    autFiber α (u * v) = coefficientFixedBodyFiberComp α contDiff_id contDiff_id
      (autFiber α u) (autFiber α v) := by
  apply Subtype.ext
  apply Subtype.ext
  rw [coefficientFixedBodyFiberComp_val]
  rfl

private theorem fiber_offset_comp (φ ψ : IdFiber (d := d) α) :
    coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα
        (coefficientFixedBodyFiberComp α contDiff_id contDiff_id φ ψ) =
      coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα φ +
        coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα ψ := by
  funext i
  apply Subtype.ext
  apply S(d).tensorEval_ext basis
  intro x
  have ht := tensorEval_coefficientFixedBodyFiberComp_orderOne α basis hα
    contDiff_id contDiff_id φ ψ x i
  dsimp only at ht
  rw [tensorEval_bodyFiber_ker α hα contDiff_id φ] at ht
  let t := coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα φ
  have hd (j : Fin d) : fderiv ℝ (fun y : E(d) ↦ id y i) (id x)
      (EuclideanSpace.single j 1) = if j = i then 1 else 0 := by
    let p : E(d) →L[ℝ] ℝ := EuclideanSpace.proj i
    change fderiv ℝ (⇑p) x (EuclideanSpace.single j 1) = _
    rw [p.fderiv]
    simp [p, PiLp.single_apply, eq_comm]
  simp only [hd] at ht
  have hsum : (∑ j : Fin d, (if j = i then (1 : ℝ) else 0) •
      S(d).tensorEval W x (t j).val) = S(d).tensorEval W x (t i).val := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [hsum] at ht
  exact ht.trans (map_add _ _ _).symm

/-- Identity-body coefficient-fixed automorphisms are the additive group of their tuples of
augmentation-ideal offsets, written multiplicatively. The product applies the right-hand
algebra automorphism first, as for the native group of algebra equivalences. -/
def identityBodyAutOffsetEquiv : identityBodyAut α d ≃* Multiplicative (Fin d → K(d)) where
  toFun u := Multiplicative.ofAdd
    (coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα (autFiber α u))
  invFun t := fiberAut α basis hα
    ((coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα).symm t.toAdd)
  left_inv u := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro z
    let q := coefficientFixedBodyFiberEquiv α (id : E(d) → E(d)) contDiff_id basis 1 hα
    change (fiberAut α basis hα (q.symm (q (autFiber α u)))).val.toAlgHom z = _
    rw [fiberAut_toAlgHom, Equiv.symm_apply_apply]
    rfl
  right_inv t := by
    apply Multiplicative.toAdd.injective
    let q := coefficientFixedBodyFiberEquiv α (id : E(d) → E(d)) contDiff_id basis 1 hα
    have hq : autFiber α (fiberAut α basis hα (q.symm t.toAdd)) = q.symm t.toAdd := by
      apply Subtype.ext
      apply Subtype.ext
      change (fiberAut α basis hα (q.symm t.toAdd)).val.toAlgHom = _
      exact fiberAut_toAlgHom α basis hα _
    change q (autFiber α (fiberAut α basis hα (q.symm t.toAdd))) = _
    rw [hq, Equiv.apply_symm_apply]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα (autFiber α (u * v)) = _
    rw [autFiber_mul, fiber_offset_comp]
    rfl

/-- The offset is the literal image of the ordinary coordinate tensor minus that tensor. -/
theorem identityBodyAutOffsetEquiv_apply_val (u : identityBodyAut α d) (i : Fin d) :
    ((identityBodyAutOffsetEquiv α basis hα u).toAdd i).val =
      u.val (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W)) -
        (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W)) := by
  change (coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα (autFiber α u) i).val = _
  rw [coefficientFixedBodyFiberEquiv_apply_val]
  change u.val (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W)) -
    (smoothPullback (id : E(d) → E(d)) contDiff_id (increment (0 : E(d)) i) ⊗ₜ[ℝ] (1 : W)) = _
  rw [pullback_id, AlgHom.id_apply]

/-- The underlying homomorphism of the inverse classifier is the literal extended Taylor map. -/
theorem identityBodyAutOffsetEquiv_symm_toAlgHom (t : Fin d → K(d)) :
    ((identityBodyAutOffsetEquiv α basis hα).symm (Multiplicative.ofAdd t)).val.toAlgHom =
      evaluateFamilyTensor basis α 1 hα
        (fun i ↦ (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W)) + (t i).val) := by
  change (fiberAut α basis hα
    ((coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα).symm t)).val.toAlgHom = _
  rw [fiberAut_toAlgHom, coefficientFixedBodyFiberEquiv_symm_val, pullback_id]
  rfl

end SyntheticDifferentialGeometry.Cahiers
