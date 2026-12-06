/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetFactorization
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianBodyOffsetFactorizationTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber ℝ
private abbrev A := S ⊗[ℝ] W
private local instance : CommRing A :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S) (B := W)
private abbrev basis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private abbrev aug := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)
private abbrev K := RingHom.ker (familyAugmentation aug 1).toRingHom

private theorem bound : RingHom.ker aug.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private abbrev p : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev axis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
private def g (z : E) : E := axis (2 * p z + 1)
private def h (z : E) : E := axis ((2 : ℝ)⁻¹ * (p z - 1))
private theorem hg : ContDiff ℝ ∞ g :=
  axis.contDiff.comp ((contDiff_const.mul p.contDiff).add contDiff_const)
private theorem hh : ContDiff ℝ ∞ h :=
  axis.contDiff.comp (contDiff_const.mul (p.contDiff.sub contDiff_const))
private theorem g_coord (z : E) : g z 0 = 2 * z 0 + 1 := by simp [g, axis]
private theorem h_coord (z : E) : h z 0 = (2 : ℝ)⁻¹ * (z 0 - 1) := by simp [h, axis]

private theorem leftBody : Function.LeftInverse h g := by
  intro z
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change h (g z) 0 = z 0
  rw [h_coord, g_coord]
  ring

private theorem rightBody : Function.RightInverse h g := by
  intro z
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change g (h z) 0 = z 0
  rw [g_coord, h_coord]
  ring

private def body : SmoothCartesianEquiv 1 := ⟨⟨g, h, leftBody, rightBody⟩, hg, hh⟩
private def thick : A ≃ₐ[ℝ] A := smoothBodyTensorEquiv body.val body.property.1 body.property.2
private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def offset (i : Fin 1) : K := ⟨(increment (0 : E) i) ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩

-- Specify the automorphism directly by the affine body and the unscaled varying offset.
private def forward : CoefficientFixedBodyFiber aug g hg :=
  (coefficientFixedBodyFiberEquiv aug g hg basis 1 bound).symm offset
private def backward : CoefficientFixedBodyFiber aug h hh :=
  firstOrderInverseOverBody aug bound hg hh basis forward
private def inputAut : CoefficientFixedAut 1 W :=
  ⟨AlgEquiv.ofAlgHom forward.val.val backward.val.val
    (comp_firstOrderInverseOverBody aug bound hg hh basis forward leftBody)
    (firstOrderInverseOverBody_comp aug bound hg hh basis forward leftBody rightBody),
    forward.val.property⟩

private theorem pull_g : smoothPullback g hg coord = (2 : ℝ) • coord + 1 := by
  apply Subtype.ext
  funext z
  rw [smoothPullback_apply]
  change (g z - 0) 0 = 2 * (z - 0) 0 + 1
  rw [sub_zero, sub_zero, g_coord]

private theorem pull_h : smoothPullback h hh coord = (2 : ℝ)⁻¹ • (coord - 1) := by
  apply Subtype.ext
  funext z
  rw [smoothPullback_apply]
  change (h z - 0) 0 = (2 : ℝ)⁻¹ * ((z - 0) 0 - 1)
  rw [sub_zero, sub_zero, h_coord]

private theorem input_x : inputAut.val x = (2 : ℝ) • x + 1 + (offset 0).val := by
  change forward.val.val x = _
  unfold forward x
  rw [coefficientFixedBodyFiberEquiv_symm_val]
  simp only [evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, pull_g, TensorProduct.add_tmul, TensorProduct.smul_tmul']

private theorem extracted_body : coefficientFixedAutBody aug basis bound inputAut = body := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  rw [coefficientFixedAutBody_apply]
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [familyBody_apply, coefficientFixedCoordinateEquiv_apply]
  change aug (S.tensorEval W z (inputAut.val x)) = g z 0
  have hz : coord.val z = z 0 := by
    change (z - 0) 0 = z 0
    rw [sub_zero]
  rw [input_x]
  simp [x, offset, Subalgebra.tensorEval_tmul, hz, smul_eq_mul, g_coord]

private theorem thick_x : thick x = (2 : ℝ) • x + 1 := by
  change (smoothBodyTensorEquiv body.val body.property.1 body.property.2 : A ≃ₐ[ℝ] A).toAlgHom x = _
  rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change (smoothPullback g hg coord) ⊗ₜ[ℝ] (1 : W) = _
  rw [pull_g, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def]

private theorem thick_symm_x : thick.symm x = (2 : ℝ)⁻¹ • (x - 1) := by
  unfold thick
  rw [smoothBodyTensorEquiv_symm]
  change (smoothBodyTensorEquiv body.val.symm body.property.2 body.property.1 :
    A ≃ₐ[ℝ] A).toAlgHom x = _
  rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  change (smoothPullback h hh coord) ⊗ₜ[ℝ] (1 : W) = _
  rw [pull_h, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def]

private def two : E := EuclideanSpace.single 0 2
private theorem eval_offset (z : E) : S.tensorEval W z (offset 0).val = z 0 • (ε : W) := by
  change S.tensorEval W z (coord ⊗ₜ[ℝ] (ε : W)) = _
  rw [Subalgebra.tensorEval_tmul]
  change (z - 0) 0 • (ε : W) = _
  rw [sub_zero]

-- Removing the body on the right gives the residual coefficient 1 at x = 2.
example : (S.tensorEval W two ((coefficientFixedAutOffset aug basis bound inputAut).val x)).snd =
    1 := by
  rw [coefficientFixedAutOffset_val, extracted_body, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  change (S.tensorEval W two (inputAut.val (thick.symm x))).snd = 1
  rw [thick_symm_x, map_smul, map_sub, map_one, input_x, map_smul, map_sub, map_add, map_add,
    map_smul, map_one, eval_offset, x, Subalgebra.tensorEval_tmul]
  norm_num [two]

-- Removing the body on the left instead transports the original offset to h(2) = 1/2.
example : (S.tensorEval W two ((thick⁻¹ * inputAut.val) x)).snd = 1 / 2 := by
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  change (S.tensorEval W two (thick.symm.toAlgHom (inputAut.val x))).snd = _
  unfold thick
  rw [smoothBodyTensorEquiv_symm, smoothBodyTensorEquiv_toAlgHom]
  have he := S.tensorEval_comp_map (smoothPullback h hh) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply h hh f two)
  have ht := AlgHom.congr_fun he (inputAut.val x)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ht
  change (S.tensorEval W two ((Algebra.TensorProduct.map (smoothPullback h hh)
    (AlgHom.id ℝ W)) (inputAut.val x))).snd = _
  rw [ht, input_x, map_add, map_add, map_smul, map_one, eval_offset, x,
    Subalgebra.tensorEval_tmul, h_coord]
  norm_num [two]

private def halfOffset (i : Fin 1) : K := ⟨(2 : ℝ)⁻¹ • (offset i).val, by
  change familyAugmentation aug 1 ((2 : ℝ)⁻¹ • (offset i).val) = 0
  rw [map_smul, show familyAugmentation aug 1 (offset i).val = 0 from (offset i).property,
    smul_zero]⟩

private def halfShift : identityBodyAut aug 1 :=
  (identityBodyAutOffsetEquiv aug basis bound).symm (Multiplicative.ofAdd halfOffset)

private theorem halfShift_x : halfShift.val x = x + (2 : ℝ)⁻¹ • (offset 0).val := by
  change halfShift.val.toAlgHom x = _
  unfold halfShift
  rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
  simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, halfOffset]

-- Reassembly applies the smooth map first, then the residual shift, and reads coefficient 2.
example : (S.tensorEval W two ((coefficientFixedAutOfFactors aug body halfShift).val x)).snd =
    2 := by
  rw [coefficientFixedAutOfFactors_val, AlgEquiv.mul_apply]
  change (S.tensorEval W two (halfShift.val (thick x))).snd = 2
  rw [thick_x, map_add, map_smul, map_one, halfShift_x, map_add, map_smul, map_add,
    map_smul, map_one, eval_offset, x, Subalgebra.tensorEval_tmul]
  norm_num [two]

-- The reversed product transports the half-offset to 5, giving 5/2 rather than 2.
example : (S.tensorEval W two ((thick * halfShift.val) x)).snd = 5 / 2 := by
  rw [AlgEquiv.mul_apply, halfShift_x]
  change (S.tensorEval W two (thick.toAlgHom (x + (2 : ℝ)⁻¹ • (offset 0).val))).snd = _
  unfold thick
  rw [smoothBodyTensorEquiv_toAlgHom]
  have he := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback g hg) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply g hg f two)) (x + (2 : ℝ)⁻¹ • (offset 0).val)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at he
  change (S.tensorEval W two ((Algebra.TensorProduct.map (smoothPullback g hg)
    (AlgHom.id ℝ W)) (x + (2 : ℝ)⁻¹ • (offset 0).val))).snd = _
  rw [he, map_add, map_smul, eval_offset, x, Subalgebra.tensorEval_tmul, g_coord]
  norm_num [two]

private def factor := coefficientFixedAutFactorEquiv (d := 1) aug basis bound
example : factor.symm (factor inputAut) = inputAut := factor.symm_apply_apply _
example : factor (factor.symm (body, halfShift)) = (body, halfShift) := factor.apply_symm_apply _

end CartesianBodyOffsetFactorizationTest
