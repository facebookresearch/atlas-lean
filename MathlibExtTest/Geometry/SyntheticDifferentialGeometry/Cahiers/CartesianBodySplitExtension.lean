/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodySplitExtension
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianBodySplitExtensionTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber ℝ
private abbrev A := S ⊗[ℝ] W
private local instance : CommRing A :=
  Algebra.TensorProduct.instCommRing (R := ℝ) (A := ↥S) (B := W)
private abbrev basis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private abbrev aug := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)
private abbrev K := RingHom.ker (familyAugmentation aug 1).toRingHom
private abbrev H := ↥(coefficientFixedAutSubgroup 1 W)
private abbrev G := (smoothCartesianPerm 1)ᵐᵒᵖ

private theorem bound : RingHom.ker aug.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private abbrev proj : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev axis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
private def affine (a c : ℝ) (z : E) : E := axis (a * proj z + c)
private theorem affine_coord (a c : ℝ) (z : E) : affine a c z 0 = a * z 0 + c := by
  simp [affine, axis]
private theorem affine_smooth (a c : ℝ) : ContDiff ℝ ∞ (affine a c) :=
  axis.contDiff.comp ((contDiff_const.mul proj.contDiff).add contDiff_const)

private def affineEquiv (a c : ℝ) (ha : a ≠ 0) : Equiv.Perm E := by
  refine ⟨affine a c, affine a⁻¹ (-(a⁻¹ * c)), ?_, ?_⟩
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

private def affineBody (a c : ℝ) (ha : a ≠ 0) : G :=
  MulOpposite.op ⟨affineEquiv a c ha, ⟨affine_smooth _ _, affine_smooth _ _⟩⟩
private def g := affineBody 2 1 (by norm_num)
private def h := affineBody 1 3 one_ne_zero
private def two : E := EuclideanSpace.single 0 2
private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def eps : A := (1 : S) ⊗ₜ[ℝ] (ε : W)

private def offset (f : S) : Fin 1 → K := fun _ ↦ ⟨f ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩
private def classify := identityBodyAutOffsetEquiv (d := 1) aug basis bound
private def shift (f : S) := classify.symm (Multiplicative.ofAdd (offset f))
private def v := shift coord
private def w := shift (coord ^ 2)
private def first : H := cartesianIdentityBodyInclusion aug v * cartesianBodySection aug g
private def second : H := cartesianIdentityBodyInclusion aug w * cartesianBodySection aug h
private def bodyHom := cartesianBodyHom (d := 1) aug basis bound

example : bodyHom (cartesianBodySection aug g) = g := cartesianBodyHom_section aug basis bound g

example : cartesianIdentityBodyInclusion aug v ∈ bodyHom.ker := by
  rw [show bodyHom = cartesianBodyHom (d := 1) aug basis bound from rfl,
    cartesianBodyHom_mem_ker]
  rw [cartesianIdentityBodyInclusion_val]
  exact v.property

private theorem body_first : bodyHom first = g := by
  change cartesianBodyHom aug basis bound
    (cartesianIdentityBodyInclusion aug v * cartesianBodySection aug g) = _
  rw [map_mul, cartesianBodyHom_section]
  have hv : cartesianIdentityBodyInclusion aug v ∈ (cartesianBodyHom aug basis bound).ker :=
    (cartesianBodyHom_mem_ker aug basis bound _).mpr (by
      rw [cartesianIdentityBodyInclusion_val]
      exact v.property)
  rw [MonoidHom.mem_ker] at hv
  rw [hv, one_mul]

private theorem body_second : bodyHom second = h := by
  change cartesianBodyHom aug basis bound
    (cartesianIdentityBodyInclusion aug w * cartesianBodySection aug h) = _
  rw [map_mul, cartesianBodyHom_section]
  have hw : cartesianIdentityBodyInclusion aug w ∈ (cartesianBodyHom aug basis bound).ker :=
    (cartesianBodyHom_mem_ker aug basis bound _).mpr (by
      rw [cartesianIdentityBodyInclusion_val]
      exact w.property)
  rw [MonoidHom.mem_ker] at hw
  rw [hw, one_mul]

-- The projection is multiplicative in the opposite group, where the order is visible at 2.
example : (bodyHom (first * second)).unop.val two 0 = 8 ∧
    (bodyHom (second * first)).unop.val two 0 = 11 := by
  rw [map_mul, map_mul, body_first, body_second]
  constructor
  · change affine 1 3 (affine 2 1 two) 0 = _
    norm_num [affine_coord, two]
  · change affine 2 1 (affine 1 3 two) 0 = _
    norm_num [affine_coord, two]

private theorem affine_section_x (a b : ℝ) (ha : a ≠ 0) :
    (cartesianBodySection (W := W) aug (affineBody a b ha)).val x =
      a • x + algebraMap ℝ A b := by
  rw [cartesianBodySection_val]
  let k := (affineBody a b ha).unop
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

private theorem shift_x (f : S) : (shift f).val x = x + f ⊗ₜ[ℝ] (ε : W) := by
  change (classify.symm (Multiplicative.ofAdd (offset f))).val.toAlgHom x = _
  unfold classify
  rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
  simp only [x, offset, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate]

private theorem first_x : first.val x = (2 : ℝ) • (x + x * eps) + 1 := by
  rw [first, Subgroup.coe_mul, cartesianIdentityBodyInclusion_val, AlgEquiv.mul_apply]
  rw [g, affine_section_x, map_one, map_add, map_smul, map_one, show v.val x = _ from shift_x coord]
  simp only [x, eps, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem second_x : second.val x = x + x ^ 2 * eps + algebraMap ℝ A 3 := by
  rw [second, Subgroup.coe_mul, cartesianIdentityBodyInclusion_val, AlgEquiv.mul_apply]
  rw [h, affine_section_x, one_smul, map_add]
  change w.val.toAlgHom x + w.val.toAlgHom (algebraMap ℝ A 3) = _
  rw [w.val.toAlgHom.commutes, show w.val.toAlgHom x = _ from shift_x (coord ^ 2)]
  simp only [x, eps, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem eval_x : S.tensorEval W two x = TrivSqZeroExt.inl (2 : ℝ) := by
  rw [x, Subalgebra.tensorEval_tmul, ← Algebra.algebraMap_eq_smul_one]
  have hx : coord.val two = 2 := by change (two - 0) 0 = 2; simp [two]
  rw [hx]
  rfl
private theorem eval_eps : S.tensorEval W two eps = ε := by simp [eps]

-- Compute the product from the actual section and offset coordinate images.
example : S.tensorEval W two ((first * second).val x) =
    TrivSqZeroExt.inl (8 : ℝ) + (29 : ℝ) • (ε : W) := by
  change S.tensorEval W two (first.val (second.val x)) = _
  rw [second_x]
  change S.tensorEval W two (first.val.toAlgHom (x + x ^ 2 * eps + algebraMap ℝ A 3)) = _
  have hx : first.val.toAlgHom x = (2 : ℝ) • (x + x * eps) + 1 := first_x
  have he : first.val.toAlgHom eps = eps := AlgHom.congr_fun first.property (ε : W)
  have hthree : algebraMap ℝ W (3 : ℝ) = TrivSqZeroExt.inl (3 : ℝ) := rfl
  simp only [map_add, map_mul, map_pow, AlgHom.commutes, he, hx,
    map_smul, map_one, eval_x, eval_eps, hthree]
  ext <;> norm_num [pow_two, DualNumber.snd_mul]

private def extension := cartesianBodyExtension (d := 1) aug basis bound
private def splitting := cartesianBodySplitting (d := 1) aug basis bound

example : extension.rightHom (splitting g) = g := splitting.rightInverse_rightHom g

example : extension.inl.range = extension.rightHom.ker := extension.range_inl_eq_ker_rightHom

example : splitting.conjAct g w =
    identityBodyConj aug g.unop.val g.unop.property.1 g.unop.property.2 w :=
  cartesianBodySplitting_conjAct aug basis bound g w

-- The native semidirect product reassembles the same first factorization.
example : (cartesianBodySemidirectEquiv aug basis bound ⟨v, g⟩).val x =
    (2 : ℝ) • (x + x * eps) + 1 := by
  rw [cartesianBodySemidirectEquiv_apply_val]
  have hs := cartesianBodySection_val (W := W) aug g
  rw [← hs]
  simpa only [first, Subgroup.coe_mul, cartesianIdentityBodyInclusion_val] using first_x

private abbrev SD :=
  identityBodyAut aug 1 ⋊[(cartesianBodySplitting (d := 1) aug basis bound).conjAct] G
private def comparison : SD ≃* H := cartesianBodySemidirectEquiv aug basis bound
private def pairG : SD := ⟨v, g⟩
private def pairH : SD := ⟨w, h⟩
private def acted := splitting.conjAct g w

private theorem product_body : g * h = affineBody 2 4 (by norm_num) := by
  apply MulOpposite.unop_injective
  apply Subtype.ext
  apply Equiv.ext
  intro z
  apply WithLp.ofLp_injective 2
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change affine 1 3 (affine 2 1 z) 0 = affine 2 4 z 0
  rw [affine_coord, affine_coord, affine_coord]
  ring

private theorem acted_offset : S.tensorEval W two ((classify acted).toAdd 0).val =
    (25 / 2 : ℝ) • (ε : W) := by
  have he := identityBodyConj_offset_val aug g.unop.val g.unop.property.1 g.unop.property.2
    basis bound w (0 : Fin 1)
  rw [← cartesianBodySplitting_conjAct aug basis bound g w] at he
  change ((classify acted).toAdd 0).val = _ at he
  have hw : (identityBodyAutOffsetEquiv aug basis bound w).toAdd = offset (coord ^ 2) := by
    change (classify (classify.symm (Multiplicative.ofAdd (offset (coord ^ 2))))).toAdd = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hw, Fin.sum_univ_one] at he
  rw [he, map_mul, Subalgebra.tensorEval_tmul]
  have hj : (bodyJacobianEntry g.unop.property.1 g.unop.property.2 (0 : Fin 1) 0).val two =
      (2 : ℝ)⁻¹ := by
    rw [bodyJacobianEntry_apply]
    have hf : (fun z ↦ g.unop.val.symm z 0) =
        fun z ↦ ((2 : ℝ)⁻¹ • proj : E →L[ℝ] ℝ) z - (2 : ℝ)⁻¹ := by
      funext z
      change affine (2 : ℝ)⁻¹ (-((2 : ℝ)⁻¹ * 1)) z 0 = _
      rw [affine_coord]
      simp [sub_eq_add_neg]
    rw [hf, fderiv_sub_const, ContinuousLinearMap.fderiv]
    simp
  have ht := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback g.unop.val g.unop.property.1)
    (AlgHom.id ℝ W) (fun f ↦ smoothPullback_apply g.unop.val g.unop.property.1 f two))
    (offset (coord ^ 2) 0).val
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at ht
  rw [hj, ht]
  have hx : coord.val (g.unop.val two) = 5 := by
    change (affine 2 1 two - 0) 0 = 5
    rw [sub_zero, affine_coord]
    norm_num [two]
  simp only [offset, Subalgebra.tensorEval_tmul, Subalgebra.coe_pow, Pi.pow_apply,
    hx, smul_mul_assoc, one_mul, smul_smul]
  norm_num

private theorem residual_x_eval : S.tensorEval W two ((v * acted).val x) =
    TrivSqZeroExt.inl (2 : ℝ) + (29 / 2 : ℝ) • (ε : W) := by
  let s := (classify acted).toAdd 0
  have hc : acted.val x = x + s.val := by
    have hs := (show (classify.symm (Multiplicative.ofAdd (classify acted).toAdd)).val.toAlgHom x =
        x + s.val by
      unfold classify
      rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
      simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
        evaluateFamily_coordinate]
      rfl)
    change (classify.symm (classify acted)).val x = _ at hs
    rwa [MulEquiv.symm_apply_apply] at hs
  obtain ⟨hv, ha⟩ := (mem_identityBodyAut aug v.val).mp v.property
  let φ : CoefficientFixedBodyFiber aug (id : E → E) contDiff_id :=
    ⟨⟨v.val.toAlgHom, hv⟩, by
      have hi : smoothPullback (id : E → E) contDiff_id = AlgHom.id ℝ S := by
        apply AlgHom.ext
        intro f
        apply Subtype.ext
        funext z
        rw [smoothPullback_apply]
        rfl
      rw [hi, AlgHom.id_comp]
      exact ha⟩
  have hfixed : S.tensorEval W two (v.val s.val) = S.tensorEval W two s.val :=
    tensorEval_bodyFiber_ker aug bound contDiff_id φ two s
  have hvx : v.val x = x + coord ⊗ₜ[ℝ] (ε : W) := shift_x coord
  have hlin : S.tensorEval W two (coord ⊗ₜ[ℝ] (ε : W)) = (2 : ℝ) • (ε : W) := by
    rw [Subalgebra.tensorEval_tmul]
    change (two - 0) 0 • (ε : W) = _
    simp [two]
  rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hc, map_add, hvx, map_add, hfixed,
    map_add, eval_x, hlin]
  change TrivSqZeroExt.inl (2 : ℝ) + (2 : ℝ) • (ε : W) +
    S.tensorEval W two ((classify acted).toAdd 0).val = _
  rw [acted_offset]
  ext <;> norm_num

private theorem product_left : (pairG * pairH).left = v * acted := rfl
private theorem product_right : (pairG * pairH).right = g * h := rfl

-- Evaluate the native semidirect product through its own factors and ordinary reassembly.
example : S.tensorEval W two ((comparison (pairG * pairH)).val x) =
    TrivSqZeroExt.inl (8 : ℝ) + (29 : ℝ) • (ε : W) := by
  unfold comparison
  rw [cartesianBodySemidirectEquiv_apply_val, product_left, product_right,
    ← cartesianBodySection_val, product_body, AlgEquiv.mul_apply, affine_section_x]
  change S.tensorEval W two ((v * acted).val.toAlgHom ((2 : ℝ) • x + algebraMap ℝ A 4)) = _
  have hfour : algebraMap ℝ W (4 : ℝ) = TrivSqZeroExt.inl (4 : ℝ) := rfl
  have hr : S.tensorEval W two ((v * acted).val.toAlgHom x) = _ := residual_x_eval
  simp only [map_add, map_smul, AlgHom.commutes, hr, hfour]
  ext <;> norm_num

private theorem comparison_pairG : comparison pairG = first := by
  apply Subtype.ext
  unfold comparison
  rw [cartesianBodySemidirectEquiv_apply_val]
  change v.val * _ = _
  rw [← cartesianBodySection_val (W := W) aug, first, Subgroup.coe_mul,
    cartesianIdentityBodyInclusion_val]
  rfl

private theorem comparison_pairH : comparison pairH = second := by
  apply Subtype.ext
  unfold comparison
  rw [cartesianBodySemidirectEquiv_apply_val]
  change w.val * _ = _
  rw [← cartesianBodySection_val (W := W) aug, second, Subgroup.coe_mul,
    cartesianIdentityBodyInclusion_val]
  rfl

-- Read the actual inverse comparison on both product orders.
example : (comparison.symm (first * second)).right.unop.val two 0 = 8 ∧
    (comparison.symm (second * first)).right.unop.val two 0 = 11 ∧
    S.tensorEval W two ((classify (comparison.symm (first * second)).left).toAdd 0).val =
      (29 / 2 : ℝ) • (ε : W) := by
  have hg' : comparison.symm first = pairG := by rw [← comparison_pairG, MulEquiv.symm_apply_apply]
  have hh' : comparison.symm second = pairH := by rw [← comparison_pairH, MulEquiv.symm_apply_apply]
  rw [map_mul, map_mul, hg', hh']
  refine ⟨?_, ?_, ?_⟩
  · rw [product_right, product_body]
    change affine 2 4 two 0 = _
    norm_num [affine_coord, two]
  · change affine 2 1 (affine 1 3 two) 0 = _
    norm_num [affine_coord, two]
  · rw [product_left]
    have hr := identityBodyAutOffsetEquiv_apply_val aug basis bound (v * acted) (0 : Fin 1)
    change ((classify (v * acted)).toAdd 0).val = (v * acted).val x - x at hr
    rw [hr, map_sub, residual_x_eval, eval_x]
    abel

end CartesianBodySplitExtensionTest
