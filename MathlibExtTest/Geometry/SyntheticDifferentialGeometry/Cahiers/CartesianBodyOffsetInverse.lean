/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianBodyOffsetInverse
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianBodyOffsetInverseTest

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

private abbrev proj : E →L[ℝ] ℝ := EuclideanSpace.proj 0
private abbrev axis : ℝ →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
private def scaleUp (z : E) : E := axis (2 * proj z + 1)
private def scaleDown (z : E) : E := axis ((2 : ℝ)⁻¹ * (proj z - 1))
private theorem up_coord (z : E) : scaleUp z 0 = 2 * z 0 + 1 := by simp [scaleUp, axis]
private theorem down_coord (z : E) : scaleDown z 0 = (2 : ℝ)⁻¹ * (z 0 - 1) := by
  simp [scaleDown, axis]
private def g : SmoothCartesianEquiv 1 := by
  refine ⟨⟨scaleUp, scaleDown, ?_, ?_⟩,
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

private def h := smoothCartesianEquivSymm g
private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def εt : A := (1 : S) ⊗ₜ[ℝ] (ε : W)
private def five : E := EuclideanSpace.single 0 5
private def offset : Fin 1 → K := fun _ ↦ ⟨(coord ^ 2) ⊗ₜ[ℝ] (ε : W), by
  change familyAugmentation aug 1 _ = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp⟩

private def classify := identityBodyAutOffsetEquiv (d := 1) aug basis bound
private def v := classify.symm (Multiplicative.ofAdd offset)
private def u := coefficientFixedAutOfFactors aug g v
private def c := identityBodyConj aug h.val h.property.1 h.property.2 v⁻¹
private def factors := coefficientFixedAutFactorEquiv (d := 1) aug basis bound

private theorem inverse_factors : factors (coefficientFixedAutInverse u) = (h, c) := by
  have hv : factors u = (g, v) := by
    simpa only [factors, coefficientFixedAutFactorEquiv_symm_apply, u] using
      factors.apply_symm_apply (g, v)
  have hi := coefficientFixedAutFactorEquiv_inverse aug basis bound u
  change factors (coefficientFixedAutInverse u) = _ at hi
  change _ = (smoothCartesianEquivSymm (factors u).1,
    identityBodyConj aug (smoothCartesianEquivSymm (factors u).1).val
      (smoothCartesianEquivSymm (factors u).1).property.1
      (smoothCartesianEquivSymm (factors u).1).property.2 (factors u).2⁻¹) at hi
  rwa [hv] at hi

private def y : A := (2 : ℝ)⁻¹ • (x - 1)
private theorem thick_g_x : (smoothBodyTensorEquiv (W := W) g.val g.property.1 g.property.2) x =
    (2 : ℝ) • x + 1 := by
  have hs : smoothPullback g.val g.property.1 coord = (2 : ℝ) • coord + 1 := by
    apply Subtype.ext
    funext z
    rw [smoothPullback_apply]
    change (scaleUp z - 0) 0 = 2 * (z - 0) 0 + 1
    rw [sub_zero, sub_zero, up_coord]
  change (smoothBodyTensorEquiv (W := W) g.val g.property.1 g.property.2).toAlgHom x = _
  rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    hs, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← Algebra.TensorProduct.one_def]

private theorem thick_h_x :
    (smoothBodyTensorEquiv (W := W) h.val h.property.1 h.property.2) x = y := by
  have hs : smoothPullback h.val h.property.1 coord = (2 : ℝ)⁻¹ • (coord - 1) := by
    apply Subtype.ext
    funext z
    rw [smoothPullback_apply, h, smoothCartesianEquivSymm_val]
    change (scaleDown z - 0) 0 = (2 : ℝ)⁻¹ * ((z - 0) 0 - 1)
    rw [sub_zero, sub_zero, down_coord]
  change (smoothBodyTensorEquiv (W := W) h.val h.property.1 h.property.2).toAlgHom x = _
  rw [smoothBodyTensorEquiv_toAlgHom, x, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    hs, ← TensorProduct.smul_tmul', TensorProduct.sub_tmul, ← Algebra.TensorProduct.one_def]
  rfl

private theorem shift_x (t : Fin 1 → K) :
    (classify.symm (Multiplicative.ofAdd t)).val x = x + (t 0).val := by
  change (classify.symm (Multiplicative.ofAdd t)).val.toAlgHom x = _
  unfold classify
  rw [identityBodyAutOffsetEquiv_symm_toAlgHom]
  simp only [x, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate]

private theorem u_x : u.val x = (2 : ℝ) • (x + x ^ 2 * εt) + 1 := by
  unfold u
  rw [coefficientFixedAutOfFactors_val, AlgEquiv.mul_apply, thick_g_x, map_add, map_smul, map_one]
  rw [show v.val x = x + (offset 0).val from shift_x offset]
  simp only [offset, x, εt, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem eval_x (z : E) : S.tensorEval W z x = TrivSqZeroExt.inl (z 0) := by
  rw [x, Subalgebra.tensorEval_tmul, ← Algebra.algebraMap_eq_smul_one]
  have hc : coord.val z = z 0 := by change (z - 0) 0 = z 0; rw [sub_zero]
  rw [hc]
  rfl
private theorem eval_eps : S.tensorEval W five εt = ε := by simp [εt]

-- Check the candidate by applying the original native automorphism, not by factoring its inverse.
private theorem native_inverse_x : u.val.symm x = y - y ^ 2 * εt := by
  have hf : u.val εt = εt := AlgHom.congr_fun u.property (ε : W)
  have hy : u.val y = x + x ^ 2 * εt := by
    unfold y
    rw [map_smul, map_sub, map_one, u_x, add_sub_cancel_right, smul_smul]
    norm_num
  have hε : εt ^ 2 = 0 := by
    rw [εt, Algebra.TensorProduct.tmul_pow, DualNumber.eps_pow_two, TensorProduct.tmul_zero]
  have hm : (x + x ^ 2 * εt) ^ 2 * εt = x ^ 2 * εt := by
    calc
      _ = x ^ 2 * εt + (2 * x ^ 3 + x ^ 4 * εt) * εt ^ 2 := by ring
      _ = _ := by rw [hε, mul_zero, add_zero]
  apply u.val.injective
  rw [AlgEquiv.apply_symm_apply, map_sub, map_mul, map_pow, hy, hf, hm, add_sub_cancel_right]

example : S.tensorEval W five ((coefficientFixedAutInverse u).val x) =
    TrivSqZeroExt.inl (2 : ℝ) - (4 : ℝ) • (ε : W) := by
  rw [coefficientFixedAutInverse_val, AlgEquiv.aut_inv, native_inverse_x, y]
  simp only [map_sub, map_smul, map_one, map_mul, map_pow, eval_x, eval_eps]
  ext <;> norm_num [five, pow_two, DualNumber.snd_mul]

private theorem inv_offset : (identityBodyAutOffsetEquiv aug basis bound v⁻¹).toAdd = -offset := by
  change (classify v⁻¹).toAdd = _
  rw [map_inv, toAdd_inv]
  unfold v
  rw [MulEquiv.apply_symm_apply]
  rfl

private theorem eval_offset (z : E) : S.tensorEval W z (offset 0).val = (z 0) ^ 2 • (ε : W) := by
  change S.tensorEval W z ((coord ^ 2) ⊗ₜ[ℝ] (ε : W)) = _
  rw [Subalgebra.tensorEval_tmul]
  change ((z - 0) 0) ^ 2 • (ε : W) = _
  rw [sub_zero]

private theorem conjugate_eval (k : SmoothCartesianEquiv 1)
    (a b : ℝ) (ha : (bodyJacobianEntry k.property.1 k.property.2 (0 : Fin 1) 0).val five = a)
    (hb : k.val five 0 = b) :
    S.tensorEval W five ((classify (identityBodyConj aug k.val k.property.1 k.property.2 v⁻¹)).toAdd
      0).val = -(a * b ^ 2) • (ε : W) := by
  have ht := identityBodyConj_offset_val aug k.val k.property.1 k.property.2 basis bound v⁻¹
    (0 : Fin 1)
  dsimp only at ht
  rw [inv_offset, Fin.sum_univ_one] at ht
  unfold classify
  rw [ht, map_mul, Subalgebra.tensorEval_tmul, ha]
  have he := AlgHom.congr_fun (S.tensorEval_comp_map (smoothPullback k.val k.property.1)
    (AlgHom.id ℝ W) (fun f ↦ smoothPullback_apply k.val k.property.1 f five)) (-(offset 0).val)
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at he
  change (a • (1 : W)) * S.tensorEval W five
    (Algebra.TensorProduct.map (smoothPullback k.val k.property.1) (AlgHom.id ℝ W)
      (-(offset 0).val)) = _
  rw [he, map_neg, eval_offset, hb]
  ext <;> simp [smul_eq_mul]

private theorem forward_jac (z : E) :
    fderiv ℝ (fun t ↦ g.val t 0) z (EuclideanSpace.single 0 1) = 2 := by
  have hf : (fun t ↦ g.val t 0) = fun t ↦ ((2 : ℝ) • proj : E →L[ℝ] ℝ) t + 1 := by
    funext t
    exact up_coord t
  rw [hf, fderiv_add_const, ContinuousLinearMap.fderiv]
  simp

private theorem residual_eval : S.tensorEval W five ((classify c).toAdd 0).val =
    (-8 : ℝ) • (ε : W) := by
  unfold c
  rw [conjugate_eval h 2 2]
  · norm_num
  · rw [bodyJacobianEntry_apply]
    have hs : h.val.symm = g.val := by rw [h, smoothCartesianEquivSymm_val, Equiv.symm_symm]
    rw [hs]
    exact forward_jac _
  · rw [h, smoothCartesianEquivSymm_apply]
    change scaleDown five 0 = 2
    rw [down_coord]
    norm_num [five]

-- The extracted inverse residual has the computed coefficient at the same parameter.
example : (S.tensorEval W five
    ((classify (factors (coefficientFixedAutInverse u)).2).toAdd 0).val).snd = -8 := by
  rw [inverse_factors]
  change (S.tensorEval W five ((classify c).toAdd 0).val).snd = _
  rw [residual_eval]
  simp

-- Reassemble the predicted pair and evaluate the two maps without rewriting to the native inverse.
example : S.tensorEval W five ((coefficientFixedAutOfFactors aug h c).val x) =
    TrivSqZeroExt.inl (2 : ℝ) - (4 : ℝ) • (ε : W) := by
  have hc : c.val x = x + ((classify c).toAdd 0).val := by
    have hs := shift_x (classify c).toAdd
    change (classify.symm (classify c)).val x = _ at hs
    rwa [MulEquiv.symm_apply_apply] at hs
  rw [coefficientFixedAutOfFactors_val, AlgEquiv.mul_apply, thick_h_x, y,
    map_smul, map_sub, map_one, hc, map_smul, map_sub, map_add, map_one, eval_x, residual_eval]
  ext <;> norm_num [five]

-- Without conjugation the residual at 5 would have infinitesimal coefficient −25, not −8.
example : (S.tensorEval W five ((classify v⁻¹).toAdd 0).val).snd = -25 := by
  change (S.tensorEval W five
    ((identityBodyAutOffsetEquiv aug basis bound v⁻¹).toAdd 0).val).snd = _
  rw [inv_offset]
  change (S.tensorEval W five (-(offset 0).val)).snd = _
  rw [map_neg, eval_offset]
  norm_num [five]

-- Conjugating in the other direction instead uses h′ at g(5) = 11.
example : (S.tensorEval W five ((classify (identityBodyConj aug g.val g.property.1
    g.property.2 v⁻¹)).toAdd 0).val).snd = -(121 / 2 : ℝ) := by
  have hj : (bodyJacobianEntry g.property.1 g.property.2 (0 : Fin 1) 0).val five =
      (2 : ℝ)⁻¹ := by
    rw [bodyJacobianEntry_apply]
    have hf : (fun z ↦ g.val.symm z 0) =
        fun z ↦ ((2 : ℝ)⁻¹ • proj : E →L[ℝ] ℝ) z - (2 : ℝ)⁻¹ := by
      funext z
      change scaleDown z 0 = _
      rw [down_coord]
      change (2 : ℝ)⁻¹ * (z 0 - 1) = (2 : ℝ)⁻¹ * z 0 - (2 : ℝ)⁻¹
      ring
    rw [hf, fderiv_sub_const, ContinuousLinearMap.fderiv]
    simp
  have hz : g.val five 0 = 11 := by
    change scaleUp five 0 = 11
    rw [up_coord]
    norm_num [five]
  rw [conjugate_eval g _ _ hj hz]
  norm_num

end CartesianBodyOffsetInverseTest
