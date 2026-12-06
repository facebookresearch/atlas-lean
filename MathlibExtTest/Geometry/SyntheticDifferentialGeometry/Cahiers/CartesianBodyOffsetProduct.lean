/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetProduct
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianBodyOffsetProductTest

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
private def affine (a c : ℝ) (z : E) : E := axis (a * p z + c)
private theorem affine_coord (a c : ℝ) (z : E) : affine a c z 0 = a * z 0 + c := by
  simp [affine, axis]
private theorem affine_smooth (a c : ℝ) : ContDiff ℝ ∞ (affine a c) :=
  axis.contDiff.comp ((contDiff_const.mul p.contDiff).add contDiff_const)

private def affineEquiv (a c : ℝ) (ha : a ≠ 0) : SmoothCartesianEquiv 1 := by
  refine ⟨⟨affine a c, affine a⁻¹ (-(a⁻¹ * c)), ?_, ?_⟩,
    affine_smooth _ _, affine_smooth _ _⟩
  · intro z
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change affine a⁻¹ (-(a⁻¹ * c)) (affine a c z) 0 = z 0
    rw [affine_coord, affine_coord, mul_add, ← mul_assoc, inv_mul_cancel₀ ha, one_mul,
      add_neg_cancel_right]
  · intro z
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change affine a c (affine a⁻¹ (-(a⁻¹ * c)) z) 0 = z 0
    rw [affine_coord, affine_coord, mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, mul_neg,
      ← mul_assoc, mul_inv_cancel₀ ha, one_mul, neg_add_cancel_right]

private def g : SmoothCartesianEquiv 1 := affineEquiv 2 1 (by norm_num)
private def h : SmoothCartesianEquiv 1 := affineEquiv 1 3 one_ne_zero
private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def e : A := (1 : S) ⊗ₜ[ℝ] (ε : W)
private def two : E := EuclideanSpace.single 0 2

private def epsilonOffset (f : S) : K := ⟨f ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩
private def linear : Fin 1 → K := fun _ ↦ epsilonOffset coord
private def quadratic : Fin 1 → K := fun _ ↦ epsilonOffset (coord ^ 2)
private def classify := identityBodyAutOffsetEquiv (d := 1) aug basis bound
private def v := classify.symm (Multiplicative.ofAdd linear)
private def w := classify.symm (Multiplicative.ofAdd quadratic)
private def first := coefficientFixedAutOfFactors aug g v
private def second := coefficientFixedAutOfFactors aug h w
private def product := coefficientFixedAutProduct first second
private def factors := coefficientFixedAutFactorEquiv (d := 1) aug basis bound
private def c := identityBodyConj aug g.val g.property.1 g.property.2 w

private theorem product_factors : factors product = (smoothCartesianEquivTrans g h, v * c) := by
  have hp := coefficientFixedAutFactorEquiv_product aug basis bound first second
  change factors product = _ at hp
  have hfirst : factors first = (g, v) := by
    simpa only [factors, coefficientFixedAutFactorEquiv_symm_apply, first] using
      factors.apply_symm_apply (g, v)
  have hsecond : factors second = (h, w) := by
    simpa only [factors, coefficientFixedAutFactorEquiv_symm_apply, second] using
      factors.apply_symm_apply (h, w)
  change factors product = (smoothCartesianEquivTrans (factors first).1 (factors second).1,
    (factors first).2 * identityBodyConj aug (factors first).1.val (factors first).1.property.1
      (factors first).1.property.2 (factors second).2) at hp
  rwa [hfirst, hsecond] at hp

private theorem affine_pull (a b : ℝ) (ha : a ≠ 0) :
    let k := affineEquiv a b ha
    (smoothBodyTensorEquiv (W := W) k.val k.property.1 k.property.2) x =
      a • x + algebraMap ℝ A b := by
  intro k
  have hs : smoothPullback k.val k.property.1 coord = a • coord + algebraMap ℝ S b := by
    apply Subtype.ext
    funext z
    rw [smoothPullback_apply]
    change (affine a b z - 0) 0 = a * (z - 0) 0 + b
    rw [sub_zero, sub_zero, affine_coord]
  change (smoothBodyTensorEquiv (W := W) k.val k.property.1 k.property.2).toAlgHom x = _
  rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hs,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
  have hc : (algebraMap ℝ S b) ⊗ₜ[ℝ] (1 : W) = algebraMap ℝ A b :=
    (Algebra.TensorProduct.includeLeft : S →ₐ[ℝ] A).commutes b
  rw [hc]

private theorem shift_x (t : Fin 1 → K) :
    (classify.symm (Multiplicative.ofAdd t)).val x = x + (t 0).val := by
  change (classify.symm (Multiplicative.ofAdd t)).val.toAlgHom x = _
  unfold classify
  rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
  simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate]

private theorem first_x : first.val x = (2 : ℝ) • (x + x * e) + 1 := by
  unfold first
  rw [coefficientFixedAutOfFactors_val, AlgEquiv.mul_apply]
  rw [show (smoothBodyTensorEquiv (W := W) g.val g.property.1 g.property.2) x =
    (2 : ℝ) • x + algebraMap ℝ A 1 from affine_pull 2 1 _]
  rw [map_one, map_add, map_smul, map_one]
  rw [show v.val x = x + (linear 0).val from shift_x linear]
  simp only [linear, epsilonOffset, x, e, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem second_x : second.val x = x + x ^ 2 * e + algebraMap ℝ A 3 := by
  unfold second
  rw [coefficientFixedAutOfFactors_val, AlgEquiv.mul_apply]
  rw [show (smoothBodyTensorEquiv (W := W) h.val h.property.1 h.property.2) x =
    (1 : ℝ) • x + algebraMap ℝ A 3 from affine_pull 1 3 _]
  rw [one_smul, map_add]
  change w.val.toAlgHom x + w.val.toAlgHom (algebraMap ℝ A 3) = _
  rw [w.val.toAlgHom.commutes, show w.val.toAlgHom x = x + (quadratic 0).val from shift_x quadratic]
  simp only [quadratic, epsilonOffset, x, e, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem first_e : first.val e = e := AlgHom.congr_fun first.property (ε : W)
private theorem eval_x (z : E) : S.tensorEval W z x = TrivSqZeroExt.inl (z 0) := by
  rw [x, Subalgebra.tensorEval_tmul, ← Algebra.algebraMap_eq_smul_one]
  have hc : coord.val z = z 0 := by change (z - 0) 0 = z 0; rw [sub_zero]
  rw [hc]
  rfl
private theorem eval_e (z : E) : S.tensorEval W z e = ε := by simp [e]

-- Directly substitute the actual coordinate images in the native product.
private theorem native_at_two : S.tensorEval W two (product.val x) =
    TrivSqZeroExt.inl (8 : ℝ) + (29 : ℝ) • (ε : W) := by
  rw [product, coefficientFixedAutProduct_val, AlgEquiv.mul_apply, second_x]
  change S.tensorEval W two (first.val.toAlgHom (x + x ^ 2 * e + algebraMap ℝ A 3)) = _
  have hx : first.val.toAlgHom x = (2 : ℝ) • (x + x * e) + 1 := first_x
  have he : first.val.toAlgHom e = e := first_e
  have hthree : algebraMap ℝ W (3 : ℝ) = TrivSqZeroExt.inl (3 : ℝ) := rfl
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, he, hx,
    map_smul, map_one, eval_x, eval_e, hthree]
  ext <;> norm_num [two, pow_two, DualNumber.snd_mul]

-- The body's value agrees with the scalar part of the native product; reversing gives 11.
private theorem body_at_two :
    (factors product).1.val two 0 = 8 ∧ (smoothCartesianEquivTrans h g).val two 0 = 11 := by
  rw [product_factors]
  constructor
  · rw [smoothCartesianEquivTrans_apply]
    change affine 1 3 (affine 2 1 two) 0 = _
    norm_num [affine_coord, two]
  · rw [smoothCartesianEquivTrans_apply]
    change affine 2 1 (affine 1 3 two) 0 = _
    norm_num [affine_coord, two]

private theorem inverse_jac : (bodyJacobianEntry g.property.1 g.property.2 (0 : Fin 1) 0).val two =
    (2 : ℝ)⁻¹ := by
  rw [bodyJacobianEntry_apply]
  have he : (fun z ↦ g.val.symm z 0) = fun z ↦ ((2 : ℝ)⁻¹ • p : E →L[ℝ] ℝ) z - 2⁻¹ := by
    funext z
    change affine (2 : ℝ)⁻¹ (-((2 : ℝ)⁻¹ * 1)) z 0 = _
    rw [affine_coord]
    simp [sub_eq_add_neg]
  rw [he, fderiv_sub_const, ContinuousLinearMap.fderiv]
  simp

private theorem conjugated_quadratic : S.tensorEval W two ((classify c).toAdd 0).val =
    (25 / 2 : ℝ) • (ε : W) := by
  have he := identityBodyConj_offset_val aug g.val g.property.1 g.property.2 basis bound
    w (0 : Fin 1)
  change ((classify c).toAdd 0).val = _ at he
  have hw : (identityBodyAutOffsetEquiv aug basis bound w).toAdd = quadratic := by
    change (classify (classify.symm (Multiplicative.ofAdd quadratic))).toAdd = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hw, Fin.sum_univ_one] at he
  rw [he, map_mul, Subalgebra.tensorEval_tmul, inverse_jac]
  have ht := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback g.val g.property.1)
    (AlgHom.id ℝ W) (fun f ↦ smoothPullback_apply g.val g.property.1 f two)) (quadratic 0).val
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ht
  rw [ht]
  have hx : coord.val (g.val two) = 5 := by
    change (affine 2 1 two - 0) 0 = 5
    rw [sub_zero, affine_coord]
    norm_num [two]
  simp only [quadratic, epsilonOffset, Subalgebra.tensorEval_tmul, Subalgebra.coe_pow, Pi.pow_apply,
    hx, smul_mul_assoc, one_mul, smul_smul]
  norm_num

-- The second contribution is 25/2, not the untransported value 4 or the forward-Jacobian value.
private theorem residual_at_two :
    S.tensorEval W two ((classify (factors product).2).toAdd 0).val = (29 / 2 : ℝ) • (ε : W) := by
  rw [product_factors, map_mul, toAdd_mul]
  have hv : (classify v).toAdd = linear := by
    unfold v
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hv]
  change S.tensorEval W two ((linear 0).val + ((classify c).toAdd 0).val) = _
  rw [map_add, conjugated_quadratic]
  have hx : coord.val two = 2 := by change (two - 0) 0 = 2; simp [two]
  simp only [linear, epsilonOffset, Subalgebra.tensorEval_tmul, hx, ← add_smul]
  norm_num

example : (S.tensorEval W two (product.val x)).fst = (factors product).1.val two 0 ∧
    (S.tensorEval W two (product.val x)).snd =
      2 * (S.tensorEval W two ((classify (factors product).2).toAdd 0).val).snd := by
  rw [native_at_two, body_at_two.1, residual_at_two]
  norm_num

-- Reassemble the predicted factors and evaluate their native product on the coordinate.
example : S.tensorEval W two
    ((coefficientFixedAutOfFactors aug (smoothCartesianEquivTrans g h) (v * c)).val x) =
      TrivSqZeroExt.inl (8 : ℝ) + (29 : ℝ) • (ε : W) := by
  have hbody : smoothCartesianEquivTrans g h = affineEquiv 2 4 (by norm_num) := by
    apply Subtype.ext
    apply Equiv.ext
    intro z
    rw [smoothCartesianEquivTrans_apply]
    apply WithLp.ofLp_injective 2
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change affine 1 3 (affine 2 1 z) 0 = affine 2 4 z 0
    simp only [affine_coord, one_mul]
    ring
  have hread : (v * c).val.toAlgHom x = x + ((classify (v * c)).toAdd 0).val := by
    have hs := shift_x ((classify (v * c)).toAdd)
    change (classify.symm (classify (v * c))).val x = _ at hs
    rw [MulEquiv.symm_apply_apply] at hs
    exact hs
  have hoff : S.tensorEval W two ((classify (v * c)).toAdd 0).val =
      (29 / 2 : ℝ) • (ε : W) := by
    rw [map_mul, toAdd_mul]
    have hv : (classify v).toAdd = linear := by
      unfold v
      rw [MulEquiv.apply_symm_apply]
      rfl
    rw [hv]
    change S.tensorEval W two ((linear 0).val + ((classify c).toAdd 0).val) = _
    rw [map_add, conjugated_quadratic]
    have hx : coord.val two = 2 := by change (two - 0) 0 = 2; simp [two]
    simp only [linear, epsilonOffset, Subalgebra.tensorEval_tmul, hx, ← add_smul]
    norm_num
  rw [coefficientFixedAutOfFactors_val, AlgEquiv.mul_apply, hbody]
  rw [affine_pull 2 4 (by norm_num)]
  change S.tensorEval W two ((v * c).val.toAlgHom ((2 : ℝ) • x + algebraMap ℝ A 4)) = _
  have hfour : algebraMap ℝ W (4 : ℝ) = TrivSqZeroExt.inl (4 : ℝ) := rfl
  simp only [map_add, map_smul, AlgHom.commutes, hread, eval_x, hoff, hfour]
  ext <;> norm_num [two]

end CartesianBodyOffsetProductTest
