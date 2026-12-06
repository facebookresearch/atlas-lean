/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFirstOrderInverseOverBody
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianFirstOrderInverseOverBodyTest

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

private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def e : A := (1 : S) ⊗ₜ[ℝ] (ε : W)
private def offset : Fin 1 → K := fun _ ↦ ⟨coord ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩

private def forward : CoefficientFixedBodyFiber aug g hg :=
  (coefficientFixedBodyFiberEquiv aug g hg basis 1 bound).symm offset
private def backward : CoefficientFixedBodyFiber aug h hh :=
  firstOrderInverseOverBody aug bound hg hh basis forward

example : forward.val.val.comp backward.val.val = AlgHom.id ℝ A :=
  comp_firstOrderInverseOverBody aug bound hg hh basis forward leftBody

example : backward.val.val.comp forward.val.val = AlgHom.id ℝ A :=
  firstOrderInverseOverBody_comp aug bound hg hh basis forward leftBody rightBody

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

private theorem jac : bodyJacobianEntry hg hh (0 : Fin 1) 0 = (2 : ℝ)⁻¹ • (1 : S) := by
  apply Subtype.ext
  funext z
  rw [bodyJacobianEntry_apply]
  have hf : (fun y ↦ h y 0) =
      fun y ↦ ((2 : ℝ)⁻¹ • p : E →L[ℝ] ℝ) y - (2 : ℝ)⁻¹ := by
    funext y
    rw [h_coord]
    change (2 : ℝ)⁻¹ * (y 0 - 1) = (2 : ℝ)⁻¹ * y 0 - (2 : ℝ)⁻¹
    ring
  rw [hf, fderiv_sub_const, ContinuousLinearMap.fderiv]
  simp

private theorem forward_x : forward.val.val x = (2 : ℝ) • x + 1 + x * e := by
  unfold forward x
  rw [coefficientFixedBodyFiberEquiv_symm_val]
  simp only [evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, pull_g, TensorProduct.add_tmul, TensorProduct.smul_tmul',
    e, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

private theorem backward_offset :
    (coefficientFixedBodyFiberEquiv aug h hh basis 1 bound backward 0).val =
      -((2 : ℝ)⁻¹ • (((2 : ℝ)⁻¹ • (x - 1)) * e)) := by
  unfold backward
  rw [firstOrderInverseOverBody_offset, firstOrderInverseOffset_val, Fin.sum_univ_one, jac]
  unfold forward
  rw [Equiv.apply_symm_apply]
  have hxe : (coord - 1) ⊗ₜ[ℝ] (ε : W) = (x - 1) * e := by
    simp only [x, e, TensorProduct.sub_tmul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  simp only [offset, map_neg, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_smul, pull_h, smul_mul_assoc, one_mul, Algebra.TensorProduct.tmul_mul_tmul,
    ← TensorProduct.smul_tmul', hxe]

private theorem backward_x : backward.val.val x =
    (2 : ℝ)⁻¹ • (x - 1) - (2 : ℝ)⁻¹ • (((2 : ℝ)⁻¹ • (x - 1)) * e) := by
  have he := coefficientFixedBodyFiberEquiv_apply_val aug h hh basis 1 bound backward (0 : Fin 1)
  change _ = backward.val.val x - _ at he
  rw [backward_offset, pull_h, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul,
    ← Algebra.TensorProduct.one_def] at he
  change -_ = backward.val.val x - (2 : ℝ)⁻¹ • (x - 1) at he
  exact (sub_eq_iff_eq_add.mp he.symm).trans (by rw [add_comm, ← sub_eq_add_neg])

private theorem forward_e : forward.val.val e = e := AlgHom.congr_fun forward.val.property (ε : W)
private theorem backward_e : backward.val.val e = e :=
  AlgHom.congr_fun backward.val.property (ε : W)
private def two : E := EuclideanSpace.single 0 2
private def five : E := EuclideanSpace.single 0 5

private theorem eval_x (z : E) : S.tensorEval W z x = TrivSqZeroExt.inl (z 0) := by
  rw [x, Subalgebra.tensorEval_tmul, ← Algebra.algebraMap_eq_smul_one]
  have hc : coord.val z = z 0 := by change (z - 0) 0 = z 0; rw [sub_zero]
  rw [hc]
  rfl

private theorem eval_e (z : E) : S.tensorEval W z e = ε := by simp [e]

-- The varying forward offset at 2 is 2ε; the corrected inverse offset at 5 is −ε.
example : (S.tensorEval W two (forward.val.val x)).snd = 2 := by
  rw [forward_x]
  simp only [map_add, map_smul, map_one, map_mul, eval_e, eval_x]
  norm_num [two, DualNumber.snd_mul]

example : (S.tensorEval W five (backward.val.val x)).snd = -1 := by
  rw [backward_x]
  simp only [map_sub, map_smul, map_one, map_mul, eval_e, eval_x]
  norm_num [five, DualNumber.snd_mul]

-- Compute the two actual composites independently of the abstract inverse equations.
example : S.tensorEval W two ((forward.val.val.comp backward.val.val) x) =
    TrivSqZeroExt.inl (2 : ℝ) := by
  rw [AlgHom.comp_apply, backward_x]
  simp only [map_sub, map_smul, map_one, map_mul, forward_e, forward_x, map_add, eval_e, eval_x]
  ext <;> norm_num [two, DualNumber.snd_mul]

example : S.tensorEval W five ((backward.val.val.comp forward.val.val) x) =
    TrivSqZeroExt.inl (5 : ℝ) := by
  rw [AlgHom.comp_apply, forward_x]
  simp only [map_sub, map_smul, map_one, map_mul, backward_e, backward_x, map_add, eval_e, eval_x]
  ext <;> norm_num [five, DualNumber.snd_mul]

private def smoothTensor (k : E → E) (hk : ContDiff ℝ ∞ k) : A →ₐ[ℝ] A :=
  Algebra.TensorProduct.map (smoothPullback k hk) (AlgHom.id ℝ W)

private theorem smoothTensor_comp_id (k l : E → E) (hk : ContDiff ℝ ∞ k)
    (hl : ContDiff ℝ ∞ l) (hkl : Function.LeftInverse l k) :
    (smoothTensor k hk).comp (smoothTensor l hl) = AlgHom.id ℝ A := by
  apply Algebra.TensorProduct.ext'
  intro f w
  simp only [smoothTensor, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hs : smoothPullback k hk (smoothPullback l hl f) = f := by
    apply Subtype.ext
    funext z
    rw [smoothPullback_apply, smoothPullback_apply, hkl z]
  rw [hs]

-- Tensor the two inverse ordinary pullbacks with the coefficient identity.
private def affineEquiv : A ≃ₐ[ℝ] A :=
  AlgEquiv.ofAlgHom (smoothTensor g hg) (smoothTensor h hh)
    (smoothTensor_comp_id g h hg hh leftBody) (smoothTensor_comp_id h g hh hg rightBody)

private theorem affineEquiv_fixed :
    affineEquiv.toAlgHom.comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight := by
  apply AlgHom.ext
  intro w
  change smoothTensor g hg ((1 : S) ⊗ₜ[ℝ] w) = (1 : S) ⊗ₜ[ℝ] w
  simp [smoothTensor]

private def extractedBody (φ : CoefficientFixedMap 1 1 W) : E → E :=
  familyBody aug (coefficientFixedCoordinateEquiv basis aug 1 bound φ)

private theorem extracted_smoothTensor (k : E → E) (hk : ContDiff ℝ ∞ k)
    (hf : (smoothTensor k hk).comp Algebra.TensorProduct.includeRight =
      Algebra.TensorProduct.includeRight) (z : E) (i : Fin 1) :
    extractedBody ⟨smoothTensor k hk, hf⟩ z i = k z i := by
  unfold extractedBody
  rw [familyBody_apply, coefficientFixedCoordinateEquiv_apply]
  simp only [smoothTensor, Algebra.TensorProduct.map_tmul,
    Subalgebra.tensorEval_tmul, smoothPullback_apply, map_smul, map_one, smul_eq_mul, mul_one]
  change (k z - 0) i = k z i
  rw [sub_zero]

-- Both extracted legs move the chosen points. The converse gives the two return trips and
-- the inverse's fixation of the nonzero coefficient tensor.
example : ∃ hf : affineEquiv.symm.toAlgHom.comp Algebra.TensorProduct.includeRight =
        Algebra.TensorProduct.includeRight,
    let G := extractedBody ⟨affineEquiv.toAlgHom, affineEquiv_fixed⟩
    let H := extractedBody ⟨affineEquiv.symm.toAlgHom, hf⟩
    affineEquiv.symm e = e ∧ G two 0 = 5 ∧ H five 0 = 2 ∧
      H (G two) 0 = 2 ∧ G (H five) 0 = 5 := by
  obtain ⟨hf, hleft, hright⟩ :=
    familyBody_inverse_of_coefficientFixedEquiv aug bound basis affineEquiv affineEquiv_fixed
  refine ⟨hf, AlgHom.congr_fun hf (ε : W), ?_, ?_, ?_, ?_⟩
  · exact (extracted_smoothTensor g hg affineEquiv_fixed two 0).trans (by
      rw [g_coord]; norm_num [two])
  · exact (extracted_smoothTensor h hh hf five 0).trans (by
      rw [h_coord]; norm_num [five])
  · exact (congrArg (fun z : E ↦ z 0) (hleft two)).trans (by simp [two])
  · exact (congrArg (fun z : E ↦ z 0) (hright five)).trans (by simp [five])

end CartesianFirstOrderInverseOverBodyTest
