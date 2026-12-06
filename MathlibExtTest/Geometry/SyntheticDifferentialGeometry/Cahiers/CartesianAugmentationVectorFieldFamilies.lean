/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianAugmentationVectorFieldFamilies
import Mathlib.Algebra.TrivSqZeroExt.Ideal

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff Manifold TensorProduct

noncomputable section

namespace CartesianAugmentationVectorFieldFamiliesTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev M := Fin 2 → ℝ
private abbrev W := TrivSqZeroExt ℝ M
private abbrev A := S ⊗[ℝ] W
private abbrev α : W →ₐ[ℝ] ℝ := TrivSqZeroExt.fstHom ℝ ℝ M
private abbrev I := RingHom.ker α.toRingHom
private abbrev K := RingHom.ker (familyAugmentation α 1).toRingHom
private local instance : CommRing A := Algebra.TensorProduct.instCommRing (A := ↥S)
private abbrev idealModule {T : Type*} [CommRing T] [Algebra ℝ T] (J : Ideal T) : Module ℝ J :=
  inferInstance
private local instance : Module ℝ I := idealModule I

private theorem bound : I ^ (1 + 1) = ⊥ := TrivSqZeroExt.kerIdeal_sq ℝ M

private def toIdeal : M ≃ₗ[ℝ] I where
  toFun v := ⟨TrivSqZeroExt.inr v, rfl⟩
  invFun w := w.val.snd
  left_inv _ := rfl
  right_inv w := Subtype.ext ((TrivSqZeroExt.mem_kerIdeal_iff_inr ℝ M w.val).mp w.property).symm
  map_add' v w := Subtype.ext ((TrivSqZeroExt.inrHom ℝ M).map_add v w)
  map_smul' k v := Subtype.ext ((TrivSqZeroExt.inrHom ℝ M).map_smul k v)

private def idealBasis : Module.Basis (Fin 2) ℝ I := (Pi.basisFun ℝ (Fin 2)).map toIdeal
private def e (a : Fin 2) : W := TrivSqZeroExt.inr (Pi.single a 1 : M)

private theorem idealBasis_val (a : Fin 2) : (idealBasis a).val = e a := by
  rw [idealBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  rfl

example : e 0 ≠ 0 ∧ e 1 ≠ 0 ∧ e 0 ≠ e 1 ∧ e 0 * e 1 = 0 := by
  refine ⟨?_, ?_, ?_, TrivSqZeroExt.inr_mul_inr _ _ _⟩
  · intro h
    simpa [e] using congrArg (fun w : W ↦ w.snd 0) h
  · intro h
    simpa [e] using congrArg (fun w : W ↦ w.snd 1) h
  · intro h
    simpa [e] using congrArg (fun w : W ↦ w.snd 0) h

private abbrev coord : S := increment (0 : E) 0
private def X : A := coord ⊗ₜ[ℝ] (1 : W)
private def c (a : Fin 2) : S := if a = 0 then coord ^ 2 else coord + algebraMap ℝ S 3
private def δ : A := ∑ a, c a ⊗ₜ[ℝ] e a
private def two : E := EuclideanSpace.single 0 2
private abbrev axis : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight
  (EuclideanSpace.single 0 1)
private def V (a : Fin 2) : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, E), E⟯ :=
  ⟨fun x ↦ axis ((c a).val x),
    (axis.contDiff.comp (show ContDiff ℝ ∞ (c a).val from (c a).property)).contMDiff⟩

private theorem V_coord (a : Fin 2) (x : E) : V a x 0 = (c a).val x := by simp [V, axis]

private theorem eval_δ (x : E) (a : Fin 2) : (S.tensorEval W x δ).snd a = (c a).val x := by
  fin_cases a <;> simp [δ, e, Subalgebra.tensorEval_tmul, TrivSqZeroExt.snd_smul,
    smul_eq_mul]

private theorem augment_δ : familyAugmentation α 1 δ = 0 := by
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply]
  simp [δ, e, Subalgebra.tensorEval_tmul]

private abbrev B := augmentationUnitBasis α idealBasis
private def O := identityBodyAutOffsetEquiv (d := 1) α B bound
private def U : identityBodyAut α 1 := O.symm (Multiplicative.ofAdd fun _ ↦ (⟨δ, augment_δ⟩ : K))
private def F := identityBodyVectorFieldFamilyEquiv (d := 1) α idealBasis bound

-- Construct the native automorphism from independent tensor coordinates.
private theorem U_X : U.val X = X + δ := by
  have ho : O U = Multiplicative.ofAdd (fun _ ↦ (⟨δ, augment_δ⟩ : K)) := O.apply_symm_apply _
  have hx := identityBodyAutOffsetEquiv_apply_val α B bound U 0
  change ((O U).toAdd 0).val = U.val X - X at hx
  rw [ho] at hx
  exact (eq_add_of_sub_eq hx.symm).trans (add_comm δ X)

example : U.val.symm X = X - δ := by
  have ho : O U = Multiplicative.ofAdd (fun _ ↦ (⟨δ, augment_δ⟩ : K)) := O.apply_symm_apply _
  have hx := identityBodyAutOffsetEquiv_apply_val α B bound U⁻¹ 0
  change ((O U⁻¹).toAdd 0).val = U.val.symm X - X at hx
  rw [map_inv, ho] at hx
  change -δ = U.val.symm X - X at hx
  rw [eq_add_of_sub_eq hx.symm, sub_eq_add_neg, add_comm]

-- Read both ideal coefficients, with neither field zero and no symmetry exchanging them.
private theorem read_U (a : Fin 2) (x : E) : (F U).toAdd a x 0 = (c a).val x := by
  rw [F, identityBodyVectorFieldFamilyEquiv_apply]
  have ho : O U = Multiplicative.ofAdd (fun _ ↦ (⟨δ, augment_δ⟩ : K)) := O.apply_symm_apply _
  change idealBasis.repr ⟨S.tensorEval W x ((O U).toAdd 0).val, _⟩ a = _
  simp only [ho, idealBasis, Module.Basis.map_repr]
  exact eval_δ x a

example : (F U).toAdd 0 two 0 = 4 ∧ (F U).toAdd 1 two 0 = 5 := by
  constructor <;> norm_num [read_U, c, coord, increment, two]

-- Start instead with the ordinary fields; the classifier's inverse has the stated native image.
example : (F.symm (Multiplicative.ofAdd V)).val X = X + δ := by
  change (F.symm (Multiplicative.ofAdd V)).val.toAlgHom X = _
  rw [F, identityBodyVectorFieldFamilyEquiv_symm_toAlgHom]
  simp only [X, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, δ, idealBasis_val]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact Subtype.ext (funext (V_coord a))

private def scale : (smoothCartesianPerm 1)ᵐᵒᵖ := MulOpposite.op
  ⟨⟨fun x ↦ (2 : ℝ) • x, fun x ↦ (2 : ℝ)⁻¹ • x,
    fun x ↦ by simp [smul_smul],
    fun x ↦ by simp [smul_smul]⟩,
    contDiff_const.smul contDiff_id, contDiff_const.smul contDiff_id⟩
private def acted := (cartesianBodySplitting (d := 1) α B bound).conjAct scale U

private theorem c_at_scaled (a : Fin 2) : (c a).val (scale.unop.val two) =
    if a = 0 then 16 else 7 := by
  fin_cases a <;> norm_num [c, scale, two, coord, increment]

private theorem pullback_read (a : Fin 2) :
    VectorField.pullback ℝ scale.unop.val (V a) two 0 = if a = 0 then 8 else 7 / 2 := by
  have hfun : (scale.unop.val : E → E) = ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ E) := by rfl
  have hder : fderiv ℝ scale.unop.val two = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
    rw [hfun, ContinuousLinearMap.fderiv]
  have hinv : (fderiv ℝ scale.unop.val two).inverse = (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E := by
    rw [hder]
    apply ContinuousLinearMap.inverse_eq <;> ext z <;> simp [smul_smul]
  rw [VectorField.pullback, hinv]
  change (2 : ℝ)⁻¹ * V a (scale.unop.val two) 0 = _
  rw [V_coord, c_at_scaled]
  split <;> norm_num

-- Direct native conjugation on the coordinate, independently of the pullback comparison.
private theorem acted_eval_snd (a : Fin 2) :
    (S.tensorEval W two (acted.val X)).snd a = if a = 0 then 8 else 7 / 2 := by
  unfold acted
  rw [cartesianBodySplitting_conjAct, identityBodyConj_val, AlgEquiv.mul_apply,
    AlgEquiv.mul_apply, AlgEquiv.aut_inv, smoothBodyTensorEquiv_symm]
  have hneg : (smoothBodyTensorEquiv (W := W) scale.unop.val.symm scale.unop.property.2
      scale.unop.property.1).toAlgHom X = (2 : ℝ)⁻¹ • X := by
    have hs : smoothPullback scale.unop.val.symm scale.unop.property.2 coord =
        (2 : ℝ)⁻¹ • coord := by
      apply Subtype.ext
      funext x
      rw [smoothPullback_apply]
      change ((2 : ℝ)⁻¹ • x - 0) 0 = (2 : ℝ)⁻¹ * (x - 0) 0
      simp
    rw [smoothBodyTensorEquiv_toAlgHom, X, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      hs, TensorProduct.smul_tmul']
  change (S.tensorEval W two ((smoothBodyTensorEquiv scale.unop.val scale.unop.property.1
    scale.unop.property.2).toAlgHom (U.val ((smoothBodyTensorEquiv scale.unop.val.symm
    scale.unop.property.2 scale.unop.property.1).toAlgHom X)))).snd a = _
  rw [hneg, smoothBodyTensorEquiv_toAlgHom]
  have he := AlgHom.congr_fun (tensorEval_comp_map_smoothPullback scale.unop.val
    scale.unop.property.1 (AlgHom.id ℝ W) two) (U.val ((2 : ℝ)⁻¹ • X))
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at he
  rw [he, map_smul, U_X, map_smul, map_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add]
  change (2 : ℝ)⁻¹ * ((S.tensorEval W (scale.unop.val two) X).snd a + _) = _
  rw [eval_δ, c_at_scaled, X, Subalgebra.tensorEval_tmul]
  simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, smul_zero, Pi.zero_apply, zero_add]
  split <;> norm_num

example (a : Fin 2) : (F acted).toAdd a two 0 = if a = 0 then 8 else 7 / 2 := by
  rw [F, identityBodyVectorFieldFamilyEquiv_apply]
  have hx := identityBodyAutOffsetEquiv_apply_val α B bound acted 0
  change ((identityBodyAutOffsetEquiv α B bound acted).toAdd 0).val = acted.val X - X at hx
  simp only [idealBasis, Module.Basis.map_repr]
  change (S.tensorEval W two ((identityBodyAutOffsetEquiv α B bound acted).toAdd 0).val).snd a = _
  rw [hx, map_sub, TrivSqZeroExt.snd_sub, Pi.sub_apply, acted_eval_snd, X,
    Subalgebra.tensorEval_tmul]
  simp

example (a : Fin 2) :
    (F acted).toAdd a two 0 = VectorField.pullback ℝ scale.unop.val (V a) two 0 := by
  have hV : (F U).toAdd = V := by
    funext b
    ext x i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact (read_U b x).trans (V_coord b x).symm
  have h := identityBodyVectorFieldFamilyEquiv_conjAct α idealBasis bound scale U a two
  change (F acted).toAdd a two = VectorField.pullback ℝ scale.unop.val ((F U).toAdd a) two at h
  rw [hV] at h
  exact congrArg (fun z : E ↦ z 0) h

example : VectorField.pullback ℝ scale.unop.val (V 0) two 0 = 8 ∧
    VectorField.pullback ℝ scale.unop.val (V 1) two 0 = 7 / 2 := by
  constructor <;> simp [pullback_read]

end CartesianAugmentationVectorFieldFamiliesTest
