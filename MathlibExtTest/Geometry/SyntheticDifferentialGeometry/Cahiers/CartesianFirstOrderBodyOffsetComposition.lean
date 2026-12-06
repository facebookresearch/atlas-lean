/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianFirstOrderBodyOffsetComposition
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation
import Mathlib.Analysis.Calculus.FDeriv.Pow

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianFirstOrderBodyOffsetCompositionTest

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
private def g (z : E) : E := axis (p z + 1)
private def h (z : E) : E := axis (p z ^ 2)
private theorem hg : ContDiff ℝ ∞ g := axis.contDiff.comp (p.contDiff.add contDiff_const)
private theorem hh : ContDiff ℝ ∞ h := axis.contDiff.comp (p.contDiff.pow 2)
private def two : E := EuclideanSpace.single 0 2

private theorem g_coord (z : E) : g z 0 = z 0 + 1 := by simp [g, axis]
private theorem h_coord (z : E) : h z 0 = (z 0) ^ 2 := by simp [h, axis]

private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def e : A := (1 : S) ⊗ₜ[ℝ] (ε : W)
private def d : A := (coord - 2) ⊗ₜ[ℝ] (ε : W)

private theorem coeff_eps_mem (f : S) : (f ⊗ₜ[ℝ] (ε : W)) ∈ K := by
  change familyAugmentation aug 1 (f ⊗ₜ[ℝ] (ε : W)) = 0
  apply Subtype.ext
  funext z
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  simp

private def innerOffset : Fin 1 → K := fun _ ↦ ⟨e, coeff_eps_mem 1⟩
private def outerOffset : Fin 1 → K := fun _ ↦ ⟨d, coeff_eps_mem (coord - 2)⟩
private def inner : CoefficientFixedBodyFiber aug g hg :=
  (coefficientFixedBodyFiberEquiv aug g hg basis 1 bound).symm innerOffset
private def outer : CoefficientFixedBodyFiber aug h hh :=
  (coefficientFixedBodyFiberEquiv aug h hh basis 1 bound).symm outerOffset
private def composite : CoefficientFixedBodyFiber aug (h ∘ g) (hh.comp hg) :=
  coefficientFixedBodyFiberComp aug hg hh inner outer

private theorem pullback_inner_coord : smoothPullback g hg coord = coord + 1 := by
  apply Subtype.ext
  funext z
  rw [smoothPullback_apply]
  change (g z - 0) 0 = (z - 0) 0 + 1
  rw [sub_zero, sub_zero, g_coord]

private theorem pullback_outer_coord : smoothPullback h hh coord = coord ^ 2 := by
  apply Subtype.ext
  funext z
  rw [smoothPullback_apply]
  change (h z - 0) 0 = ((z - 0) 0) ^ 2
  rw [sub_zero, sub_zero, h_coord]

private theorem inner_x : inner.val.val x = x + 1 + e := by
  unfold inner x
  rw [coefficientFixedBodyFiberEquiv_symm_val]
  simp only [evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, pullback_inner_coord, TensorProduct.add_tmul]
  rfl

private theorem outer_x : outer.val.val x = x ^ 2 + d := by
  unfold outer x
  rw [coefficientFixedBodyFiberEquiv_symm_val]
  simp only [evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one,
    evaluateFamily_coordinate, pullback_outer_coord, Algebra.TensorProduct.tmul_pow, one_pow]
  rfl

private theorem eval_inner_x : S.tensorEval W two (inner.val.val x) = 3 + ε := by
  rw [inner_x]
  simp only [x, e, map_add, map_one, Subalgebra.tensorEval_tmul, Subalgebra.coe_one,
    Pi.one_apply, one_smul, ← Algebra.algebraMap_eq_smul_one]
  have hx : coord.val two = 2 := by
    change (two - 0) 0 = 2
    simp [two]
  rw [hx, map_ofNat]
  norm_num

private theorem transported_offset : S.tensorEval W two (inner.val.val d) = ε := by
  have htwo : (2 : A) = (2 : S) ⊗ₜ[ℝ] (1 : W) :=
    (map_ofNat (Algebra.TensorProduct.includeLeft : S →ₐ[ℝ] A) 2).symm
  have hd : d = (x - 2) * e := by
    simp only [d, x, e, htwo, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.sub_tmul]
  have hfixed : inner.val.val e = e := AlgHom.congr_fun inner.val.property (ε : W)
  rw [hd, map_mul, map_sub, map_ofNat, hfixed, map_mul, map_sub, map_ofNat, eval_inner_x]
  have heval : S.tensorEval W two e = ε := by simp [e]
  rw [heval]
  ring_nf
  simp [pow_two]

private theorem jacobian_offset :
    (∑ j : Fin 1, fderiv ℝ (fun z ↦ h z 0) (g two) (EuclideanSpace.single j 1) •
      S.tensorEval W two (innerOffset j).val) = (6 : ℝ) • (ε : W) := by
  rw [Fin.sum_univ_one]
  have hd : fderiv ℝ (fun z ↦ h z 0) (g two) (EuclideanSpace.single 0 1) = 6 := by
    simp_rw [h_coord]
    change fderiv ℝ (fun z : E ↦ p z ^ 2) (g two) (EuclideanSpace.single 0 1) = _
    have hp : HasFDerivAt (fun z : E ↦ p z) p (g two) := p.hasFDerivAt
    rw [(hp.pow 2).fderiv]
    norm_num [g_coord, two]
  rw [hd]
  change (6 : ℝ) • S.tensorEval W two e = _
  simp [e]

private theorem composite_body_value :
    (smoothPullback (h ∘ g) (hh.comp hg) coord).val two = 9 := by
  rw [smoothPullback_apply]
  change (h (g two) - 0) 0 = 9
  rw [sub_zero, h_coord, g_coord]
  norm_num [two]

-- The chain rule keeps the two terms, one from the derivative and one from transport.
example : S.tensorEval W two
    (coefficientFixedBodyFiberEquiv aug (h ∘ g) (hh.comp hg) basis 1 bound composite 0).val =
      (6 : ℝ) • (ε : W) + ε := by
  have hc := congrArg (fun z : A ↦ S.tensorEval W two z)
    (coefficientFixedBodyFiberComp_orderOne aug basis bound hg hh inner outer (0 : Fin 1))
  unfold inner outer at hc
  simp only [Equiv.apply_symm_apply, map_add, map_sum, map_mul, Subalgebra.tensorEval_tmul,
    bodyJacobianEntry_apply, Algebra.smul_def, mul_one] at hc
  simp only [← Algebra.smul_def] at hc
  change S.tensorEval W two
      (coefficientFixedBodyFiberEquiv aug (h ∘ g) (hh.comp hg) basis 1 bound composite 0).val =
    (∑ j : Fin 1, fderiv ℝ (fun z ↦ h z 0) (g two) (EuclideanSpace.single j 1) •
      S.tensorEval W two (innerOffset j).val) + S.tensorEval W two (inner.val.val d) at hc
  rwa [jacobian_offset, transported_offset] at hc

-- The actual composite reduces to the ordinary composite body at the same parameter.
example : (familyAugmentation aug 1 (composite.val.val x)).val two = 9 := by
  have hc := AlgHom.congr_fun composite.property x
  change familyAugmentation aug 1 (composite.val.val x) =
    smoothPullback (h ∘ g) (hh.comp hg) (familyAugmentation aug 1 x) at hc
  have hx : familyAugmentation aug 1 x = coord := by
    apply Subtype.ext
    funext z
    rw [x, familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul, map_one, smul_eq_mul,
      mul_one]
  rw [hc, hx, composite_body_value]

-- Direct computation of the substituted coordinate and of its ordinary body gives 7ε.
example : (S.tensorEval W two
    (coefficientFixedBodyFiberEquiv aug (h ∘ g) (hh.comp hg) basis 1 bound composite 0).val).snd =
      7 := by
  rw [coefficientFixedBodyFiberEquiv_apply_val, map_sub, Subalgebra.tensorEval_tmul,
    composite_body_value, ← Algebra.algebraMap_eq_smul_one, map_ofNat]
  rw [composite, coefficientFixedBodyFiberComp_val, AlgHom.comp_apply]
  change (S.tensorEval W two (inner.val.val (outer.val.val x)) - (9 : W)).snd = 7
  rw [outer_x, map_add, map_pow, map_add, map_pow, eval_inner_x, transported_offset]
  have hthree : (3 : W) = TrivSqZeroExt.inl (3 : ℝ) :=
    (map_ofNat (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ) 3).symm
  have hnine : (9 : W) = TrivSqZeroExt.inl (9 : ℝ) :=
    (map_ofNat (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ) 9).symm
  rw [hthree, hnine]
  norm_num [pow_two, DualNumber.snd_mul]

end CartesianFirstOrderBodyOffsetCompositionTest
