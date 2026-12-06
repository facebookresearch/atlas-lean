/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianDualVectorFields

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber Manifold TensorProduct

noncomputable section

namespace CartesianDualVectorFieldsTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber ℝ
private abbrev A := S ⊗[ℝ] W
private local instance : CommRing A :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S) (B := W)
private abbrev basis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private theorem bound : RingHom.ker realDualAugmentation.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private abbrev proj : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev axis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
private def scaleUp (z : E) : E := axis (2 * proj z + 1)
private def scaleDown (z : E) : E := axis ((2 : ℝ)⁻¹ * (proj z - 1))
private theorem up_coord (z : E) : scaleUp z 0 = 2 * z 0 + 1 := by simp [scaleUp, axis]
private theorem down_coord (z : E) : scaleDown z 0 = (2 : ℝ)⁻¹ * (z 0 - 1) := by
  simp [scaleDown, axis]
private def g : (smoothCartesianPerm 1)ᵐᵒᵖ := by
  refine MulOpposite.op ⟨⟨scaleUp, scaleDown, ?_, ?_⟩,
    axis.contDiff.comp ((contDiff_const.mul proj.contDiff).add contDiff_const),
    axis.contDiff.comp (contDiff_const.mul (proj.contDiff.sub contDiff_const))⟩
  · intro z
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change scaleDown (scaleUp z) 0 = z 0
    rw [down_coord, up_coord]
    ring
  · intro z
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change scaleUp (scaleDown z) 0 = z 0
    rw [up_coord, down_coord]
    ring

private def V : CartesianSmoothVectorField 1 :=
  ⟨fun z ↦ axis (proj z ^ 2), (axis.contDiff.comp (proj.contDiff.pow 2)).contMDiff⟩
private theorem V_coord (z : E) : V z 0 = (z 0) ^ 2 := by simp [V, axis]
private def u := (dualIdentityBodyVectorFieldEquiv (d := 1)).symm (Multiplicative.ofAdd V)
private def L := cartesianBodySplitting (d := 1) realDualAugmentation basis bound
private def acted := L.conjAct g u

private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def two : E := EuclideanSpace.single 0 2

-- Construct the shift from the ordinary vector field, and read its actual coordinate.
private theorem u_x : u.val x = x + (coord ^ 2) ⊗ₜ[ℝ] (ε : W) := by
  have hV : (⟨fun z ↦ V z 0, proj.contDiff.comp V.contMDiff.contDiff⟩ : S) = coord ^ 2 := by
    apply Subtype.ext
    funext z
    change V z 0 = ((z - 0) 0) ^ 2
    rw [V_coord, sub_zero]
  change (dualIdentityBodyVectorFieldEquiv.symm (Multiplicative.ofAdd V)).val.toAlgHom x = _
  rw [dualIdentityBodyVectorFieldEquiv_symm_toAlgHom]
  simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, dualOffsetVectorFieldEquiv_symm_val]
  rw [hV]

private theorem read_forward : (S.tensorEval W two (acted.val x)).snd = 25 / 2 := by
  unfold acted L
  rw [cartesianBodySplitting_conjAct, identityBodyConj_val, AlgEquiv.mul_apply,
    AlgEquiv.mul_apply, AlgEquiv.aut_inv, smoothBodyTensorEquiv_symm]
  have ht : (smoothBodyTensorEquiv (W := W) g.unop.val.symm g.unop.property.2
      g.unop.property.1).toAlgHom x = (2 : ℝ)⁻¹ • (x - 1) := by
    have hs : smoothPullback g.unop.val.symm g.unop.property.2 coord =
        (2 : ℝ)⁻¹ • (coord - 1) := by
      apply Subtype.ext
      funext z
      rw [smoothPullback_apply]
      change (scaleDown z - 0) 0 = (2 : ℝ)⁻¹ * ((z - 0) 0 - 1)
      rw [sub_zero, sub_zero, down_coord]
    rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      hs, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def]
  change (S.tensorEval W two ((smoothBodyTensorEquiv (W := W) g.unop.val g.unop.property.1
    g.unop.property.2).toAlgHom (u.val ((smoothBodyTensorEquiv (W := W) g.unop.val.symm
      g.unop.property.2 g.unop.property.1).toAlgHom x)))).snd = _
  rw [ht, smoothBodyTensorEquiv_toAlgHom]
  have he := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback g.unop.val g.unop.property.1)
    (AlgHom.id ℝ W) (fun f ↦ smoothPullback_apply g.unop.val g.unop.property.1 f two))
      (u.val ((2 : ℝ)⁻¹ • (x - 1)))
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at he
  rw [he, map_smul, map_sub, map_one, u_x]
  simp only [map_smul, map_sub, map_add, map_one, x, Subalgebra.tensorEval_tmul,
    Subalgebra.coe_pow, Pi.pow_apply, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_smul, DualNumber.snd_eps, TrivSqZeroExt.snd_one, smul_eq_mul]
  have hx : coord.val (g.unop.val two) = 5 := by
    change (scaleUp two - 0) 0 = 5
    rw [sub_zero, up_coord]
    norm_num [two]
  rw [hx]
  norm_num

-- Reading the conjugated automorphism gives the new field value, not the old value 4.
example : (dualIdentityBodyVectorFieldEquiv acted).toAdd two 0 = 25 / 2 := by
  rw [dualIdentityBodyVectorFieldEquiv_apply, identityBodyAutOffsetEquiv_apply_val, map_sub]
  change (S.tensorEval W two (acted.val x) - S.tensorEval W two x).snd = _
  rw [TrivSqZeroExt.snd_sub, read_forward, x, Subalgebra.tensorEval_tmul]
  simp

-- Calculate ordinary pullback independently from the forward derivative of the affine body.
private theorem pullback_at_two : VectorField.pullback ℝ g.unop.val V two 0 = 25 / 2 := by
  have hfun : (g.unop.val : E → E) = fun z ↦ ((2 : ℝ) • ContinuousLinearMap.id ℝ E) z + axis 1 := by
    funext z
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change scaleUp z 0 = 2 * z 0 + (axis 1) 0
    rw [up_coord]
    simp [axis]
  have hder : fderiv ℝ g.unop.val two = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [hfun, fderiv_add_const, ContinuousLinearMap.fderiv]
  have hinv : (fderiv ℝ g.unop.val two).inverse = (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E := by
    rw [hder]
    apply ContinuousLinearMap.inverse_eq <;> ext z <;>
      simp [smul_smul]
  rw [VectorField.pullback, hinv]
  change (2 : ℝ)⁻¹ * V (g.unop.val two) 0 = _
  rw [V_coord]
  change (2 : ℝ)⁻¹ * (scaleUp two 0) ^ 2 = _
  rw [up_coord]
  norm_num [two]

example : (dualIdentityBodyVectorFieldEquiv acted).toAdd two 0 =
    VectorField.pullback ℝ g.unop.val V two 0 := by
  have ha := dualIdentityBodyVectorFieldEquiv_conjAct g u two
  change (dualIdentityBodyVectorFieldEquiv acted).toAdd two = _ at ha
  have hu : (dualIdentityBodyVectorFieldEquiv u).toAdd = V := by
    unfold u
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hu] at ha
  exact congrArg (fun z : E ↦ z 0) ha

end CartesianDualVectorFieldsTest
