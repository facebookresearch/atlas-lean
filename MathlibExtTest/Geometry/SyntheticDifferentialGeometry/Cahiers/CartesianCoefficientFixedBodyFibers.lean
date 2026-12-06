/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianCoefficientFixedBodyFibers
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianCoefficientFixedBodyFibersTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
private abbrev S := smoothFunctions E
private abbrev W := DualNumber ℝ
private abbrev A := S ⊗[ℝ] W
private abbrev basis := DualNumber.basisAlong (Module.Basis.singleton Unit ℝ)
private abbrev aug := DualNumber.augmentationAlong (AlgHom.id ℝ ℝ)

private theorem bound : RingHom.ker aug.toRingHom ^ (1 + 1) = ⊥ := by
  apply DualNumber.ker_augmentationAlong_pow_succ
  rw [pow_one, ← RingHom.injective_iff_ker_eq_bot]
  exact Function.injective_id

private def squareBody (z : E) : E := EuclideanSpace.single 0 ((z 0) ^ 2)

private theorem squareBody_smooth : ContDiff ℝ ∞ squareBody := by
  let lin : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have h : ContDiff ℝ ∞ (fun z : E ↦ (z 0) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 2
  convert lin.contDiff.comp h using 1
  funext z
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [squareBody, lin]

private abbrev coord : S := increment (0 : E) 0
private def ordinary : A := smoothPullback squareBody squareBody_smooth coord ⊗ₜ[ℝ] (1 : W)
private def infinitesimal : A := (1 : S) ⊗ₜ[ℝ] (ε : W)
private abbrev K := RingHom.ker (familyAugmentation aug 1).toRingHom

private def offset : Fin 1 → K := fun _ ↦ ⟨infinitesimal, by
  change familyAugmentation aug 1 infinitesimal = 0
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply]
  simp [infinitesimal]⟩

private def classifier : CoefficientFixedBodyFiber aug squareBody squareBody_smooth ≃
    (Fin 1 → K) := coefficientFixedBodyFiberEquiv aug squareBody squareBody_smooth basis 1 bound

private def ordinaryMap : CoefficientFixedBodyFiber aug squareBody squareBody_smooth :=
  classifier.symm (fun _ ↦ 0)

private def shiftedMap : CoefficientFixedBodyFiber aug squareBody squareBody_smooth :=
  classifier.symm offset

example : classifier shiftedMap = offset := classifier.apply_symm_apply _

example (φ : CoefficientFixedBodyFiber aug squareBody squareBody_smooth) :
    classifier.symm (classifier φ) = φ := classifier.symm_apply_apply _

private theorem ordinary_at (x : E) : S.tensorEval W x ordinary = (x 0) ^ 2 • (1 : W) := by
  unfold ordinary
  rw [Subalgebra.tensorEval_tmul, smoothPullback_apply]
  change (squareBody x - 0) 0 • (1 : W) = _
  simp [squareBody]

private theorem ordinary_coordinate : ordinaryMap.val.val (coord ⊗ₜ[ℝ] (1 : W)) = ordinary := by
  change ((coefficientFixedBodyFiberEquiv aug squareBody squareBody_smooth basis 1 bound).symm
    (fun _ ↦ (0 : K))).val.val _ = _
  rw [coefficientFixedBodyFiberEquiv_symm_val]
  simp [ordinary, ← Algebra.TensorProduct.one_def]

private theorem shifted_coordinate :
    shiftedMap.val.val (coord ⊗ₜ[ℝ] (1 : W)) = ordinary + infinitesimal := by
  change ((coefficientFixedBodyFiberEquiv aug squareBody squareBody_smooth basis 1 bound).symm
    offset).val.val _ = _
  rw [coefficientFixedBodyFiberEquiv_symm_val]
  simp [ordinary, offset, ← Algebra.TensorProduct.one_def]

-- Both maps have the same nonlinear body, but their smooth coordinates differ at zero.
example (x : E) : (familyAugmentation aug 1 (shiftedMap.val.val (coord ⊗ₜ[ℝ] (1 : W)))).val x =
    (x 0) ^ 2 := by
  rw [shifted_coordinate, familyAugmentation_apply, map_add, ordinary_at]
  simp [infinitesimal, smul_eq_mul]

example : ordinaryMap ≠ shiftedMap := by
  intro h
  have hh := congrArg (fun φ : CoefficientFixedBodyFiber aug squareBody squareBody_smooth ↦
    (S.tensorEval W (0 : E) (φ.val.val (coord ⊗ₜ[ℝ] (1 : W)))).snd) h
  simp only [ordinary_coordinate, shifted_coordinate, map_add, ordinary_at] at hh
  simp [infinitesimal] at hh

-- On the other factor, both maps fix the actual nonzero infinitesimal coefficient.
example : ordinaryMap.val.val infinitesimal = infinitesimal ∧
    shiftedMap.val.val infinitesimal = infinitesimal :=
  ⟨AlgHom.congr_fun ordinaryMap.val.property (ε : W),
    AlgHom.congr_fun shiftedMap.val.property (ε : W)⟩

end CartesianCoefficientFixedBodyFibersTest
