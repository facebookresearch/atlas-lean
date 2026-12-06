/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianIdentityBodyConjugation
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianIdentityBodyConjugationTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber ℝ
private abbrev A := S ⊗[ℝ] W
private local instance : CommRing A :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S) (B := W)
private abbrev basis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private abbrev aug := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)
private abbrev K := RingHom.ker (familyAugmentation aug 1).toRingHom
private abbrev Aut := identityBodyAut aug 1

private theorem bound : RingHom.ker aug.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private abbrev p : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev axis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
private def affine (z : E) : E := axis (2 * p z + 1)
private def unscale (z : E) : E := axis ((2 : ℝ)⁻¹ * (p z - 1))
private theorem affine_coord (z : E) : affine z 0 = 2 * z 0 + 1 := by simp [affine, axis]
private theorem unscale_coord (z : E) : unscale z 0 = (2 : ℝ)⁻¹ * (z 0 - 1) := by
  simp [unscale, axis]
private def g : E ≃ E where
  toFun := affine
  invFun := unscale
  left_inv z := by
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change unscale (affine z) 0 = z 0
    rw [unscale_coord, affine_coord]
    ring
  right_inv z := by
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change affine (unscale z) 0 = z 0
    rw [affine_coord, unscale_coord]
    ring
private theorem hg : ContDiff ℝ ∞ g :=
  axis.contDiff.comp ((contDiff_const.mul p.contDiff).add contDiff_const)
private theorem hh : ContDiff ℝ ∞ g.symm :=
  axis.contDiff.comp (contDiff_const.mul (p.contDiff.sub contDiff_const))

private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def two : E := EuclideanSpace.single 0 2
private def offset : Fin 1 → K := fun _ ↦ ⟨coord ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩
private def classify : Aut ≃* Multiplicative (Fin 1 → K) :=
  identityBodyAutOffsetEquiv aug basis bound
private def u : Aut := classify.symm (Multiplicative.ofAdd offset)

private theorem u_x : u.val x = x + (offset 0).val := by
  change ((identityBodyAutOffsetEquiv aug basis bound).symm
    (Multiplicative.ofAdd offset)).val.toAlgHom x = _
  rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
  simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate]

private theorem jacobian : (bodyJacobianEntry hg hh (0 : Fin 1) 0).val two = (2 : ℝ)⁻¹ := by
  rw [bodyJacobianEntry_apply]
  have hf : (fun y ↦ g.symm y 0) =
      fun y ↦ ((2 : ℝ)⁻¹ • p : E →L[ℝ] ℝ) y - (2 : ℝ)⁻¹ := by
    funext y
    change unscale y 0 = _
    rw [unscale_coord]
    change (2 : ℝ)⁻¹ * (y 0 - 1) = (2 : ℝ)⁻¹ * y 0 - (2 : ℝ)⁻¹
    ring
  rw [hf, fderiv_sub_const, ContinuousLinearMap.fderiv]
  simp

private theorem at_image : (g two) 0 = 5 := by
  change affine two 0 = 5
  rw [affine_coord]
  norm_num [two]

private theorem eval_offset (z : E) :
    S.tensorEval W z (offset 0).val = z 0 • (ε : W) := by
  change S.tensorEval W z (coord ⊗ₜ[ℝ] (ε : W)) = _
  rw [Subalgebra.tensorEval_tmul]
  change (z - 0) 0 • (ε : W) = _
  rw [sub_zero]

-- The inverse derivative contributes 1/2, and ordinary pullback reads the offset at 5.
example : (S.tensorEval W two
    ((classify (identityBodyConj aug g hg hh u)).toAdd 0).val).snd = 5 / 2 := by
  have hc := identityBodyConj_offset_val aug g hg hh basis bound u (0 : Fin 1)
  change ((classify (identityBodyConj aug g hg hh u)).toAdd 0).val = _ at hc
  have hu : (identityBodyAutOffsetEquiv aug basis bound u).toAdd = offset := by
    change (classify (classify.symm (Multiplicative.ofAdd offset))).toAdd = offset
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hu, Fin.sum_univ_one] at hc
  rw [hc, map_mul, Subalgebra.tensorEval_tmul, jacobian]
  have ht := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback g hg) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply g hg f two)) (offset 0).val
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ht
  rw [ht, eval_offset, at_image, smul_mul_assoc, one_mul, smul_smul]
  norm_num

private theorem inverse_pull_coord :
    (smoothBodyTensorEquiv (W := W) g hg hh).symm x = (2 : ℝ)⁻¹ • (x - 1) := by
  have hs : smoothPullback g.symm hh coord = (2 : ℝ)⁻¹ • (coord - 1) := by
    apply Subtype.ext
    funext z
    rw [smoothPullback_apply]
    change (unscale z - 0) 0 = (2 : ℝ)⁻¹ * ((z - 0) 0 - 1)
    rw [sub_zero, sub_zero, unscale_coord]
  rw [smoothBodyTensorEquiv_symm]
  change (smoothBodyTensorEquiv (W := W) g.symm hh hg).toAlgHom x = _
  rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, hs, AlgHom.id_apply,
    ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def]

-- The actual native conjugate reads the same coefficient without using the offset formula.
private theorem conjugate_coeff :
    (S.tensorEval W two ((identityBodyConj aug g hg hh u).val x)).snd = 5 / 2 := by
  rw [identityBodyConj_val, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
    inverse_pull_coord]
  change (S.tensorEval W two ((smoothBodyTensorEquiv (W := W) g hg hh).toAlgHom
    (u.val ((2 : ℝ)⁻¹ • (x - 1))))).snd = _
  rw [smoothBodyTensorEquiv_toAlgHom]
  have he := S.tensorEval_comp_map (smoothPullback g hg) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply g hg f two)
  have ht := AlgHom.congr_fun he (u.val ((2 : ℝ)⁻¹ • (x - 1)))
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ht
  rw [ht, map_smul, map_sub, map_one, u_x, map_smul, map_sub, map_add, map_one, eval_offset,
    at_image, x, Subalgebra.tensorEval_tmul]
  norm_num

-- Conjugation moves the original shift, whose coefficient at the same parameter is 2.
example : identityBodyConj aug g hg hh u ≠ u := by
  intro he
  have hn := congrArg (fun v : Aut ↦ (S.tensorEval W two (v.val x)).snd) he
  rw [conjugate_coeff, u_x, map_add, eval_offset, x, Subalgebra.tensorEval_tmul] at hn
  norm_num [two] at hn

private theorem derivative_affine (z : E) :
    fderiv ℝ (fun y ↦ g y 0) z (EuclideanSpace.single 0 1) = 2 := by
  have hf : (fun y ↦ g y 0) = fun y ↦ ((2 : ℝ) • p : E →L[ℝ] ℝ) y + 1 := by
    funext y
    exact affine_coord y
  rw [hf, fderiv_add_const, ContinuousLinearMap.fderiv]
  simp

-- Using the forward derivative at the same transported point would instead give 10ε.
example : (fderiv ℝ (fun y ↦ g y 0) (g two) (EuclideanSpace.single 0 1) •
    S.tensorEval W (g two) (offset 0).val).snd = 10 := by
  rw [derivative_affine, eval_offset, at_image, smul_smul]
  norm_num

-- Reversing the native conjugation uses the other Jacobian and transports to 1/2.
example : (S.tensorEval W two
    ((classify (identityBodyConj aug g.symm hh hg u)).toAdd 0).val).snd = 1 := by
  have hc := identityBodyConj_offset_val aug g.symm hh hg basis bound u (0 : Fin 1)
  change ((classify (identityBodyConj aug g.symm hh hg u)).toAdd 0).val = _ at hc
  have hu : (identityBodyAutOffsetEquiv aug basis bound u).toAdd = offset := by
    change (classify (classify.symm (Multiplicative.ofAdd offset))).toAdd = offset
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hu, Fin.sum_univ_one] at hc
  rw [hc, map_mul, Subalgebra.tensorEval_tmul, bodyJacobianEntry_apply, Equiv.symm_symm,
    derivative_affine]
  have ht := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback g.symm hh) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply g.symm hh f two)) (offset 0).val
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ht
  have hpoint : g.symm two 0 = (2 : ℝ)⁻¹ := by
    change unscale two 0 = _
    rw [unscale_coord]
    norm_num [two]
  rw [ht, eval_offset, hpoint, smul_mul_assoc, one_mul, smul_smul]
  norm_num

end CartesianIdentityBodyConjugationTest
