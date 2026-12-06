/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianCoefficientFixedMaps
import MathlibExt.RingTheory.DualNumber.NilpotentAugmentation

open ContDiffTaylor SyntheticDifferentialGeometry.Cahiers
open scoped ContDiff DualNumber TensorProduct

noncomputable section

namespace CartesianCoefficientFixedMapsTest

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

private abbrev coord : S := increment (0 : E) 0
private def x : A := coord ⊗ₜ[ℝ] (1 : W)
private def value : W := 1 + ε

private def insertCoeff : W →ₐ[ℝ] A := Algebra.TensorProduct.includeRight
private def insertSmooth : S →ₐ[ℝ] A := Algebra.TensorProduct.includeLeft

-- A point evaluator on the line, then the coefficient inclusion into the tensor family.
private def point : S →ₐ[ℝ] W :=
  evaluateAugmented aug 1 (fun _ : Fin 1 ↦ value) bound

private def pointLift : CoefficientFixedMap 1 1 W :=
  ⟨Algebra.TensorProduct.lift (insertCoeff.comp point) insertCoeff (fun _ _ ↦ Commute.all _ _),
    Algebra.TensorProduct.lift_comp_includeRight' _ _ _⟩

private def classifier : CoefficientFixedMap 1 1 W ≃ (Fin 1 → A) :=
  coefficientFixedCoordinateEquiv basis aug 1 bound

private theorem point_x : pointLift.val x = insertCoeff value := by
  simp only [pointLift, x, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, map_one, mul_one,
    point, evaluateAugmented_coordinate]

example (i : Fin 1) : classifier pointLift i = insertCoeff value := by
  have h : i = 0 := Subsingleton.elim _ _
  rw [h]
  have hcoord := coefficientFixedCoordinateEquiv_apply basis aug 1 bound pointLift (0 : Fin 1)
  change classifier pointLift 0 = _ at hcoord
  rw [hcoord]
  exact point_x

example : classifier.symm (classifier pointLift) = pointLift := classifier.symm_apply_apply _

example (u : Fin 1 → A) : classifier (classifier.symm u) = u := classifier.apply_symm_apply _

-- The outer square comes from ordinary smooth pullback, lifted independently on both factors.
private def squareMap (z : E) : E := EuclideanSpace.single 0 ((z 0) ^ 2)

private theorem squareMap_smooth : ContDiff ℝ ∞ squareMap := by
  let lin : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have h : ContDiff ℝ ∞ (fun z : E ↦ (z 0) ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).pow 2
  convert lin.contDiff.comp h using 1
  funext z
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [squareMap, lin]

private def squareLift : CoefficientFixedMap 1 1 W :=
  ⟨Algebra.TensorProduct.lift (insertSmooth.comp (smoothPullback squareMap squareMap_smooth))
    insertCoeff (fun _ _ ↦ Commute.all _ _), Algebra.TensorProduct.lift_comp_includeRight' _ _ _⟩

private theorem square_x : squareLift.val x = x ^ 2 := by
  have hp : smoothPullback squareMap squareMap_smooth coord = coord ^ 2 := by
    apply Subtype.ext
    funext z
    rw [smoothPullback_apply]
    change (squareMap z - 0) 0 = ((z - 0) 0) ^ 2
    simp [squareMap]
  simp only [squareLift, x, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, map_one,
    mul_one, hp, map_pow]
  rfl

private def composed : CoefficientFixedMap 1 1 W :=
  ⟨pointLift.val.comp squareLift.val, by rw [AlgHom.comp_assoc, squareLift.property,
    pointLift.property]⟩

example : classifier composed = fun i ↦ pointLift.val (classifier squareLift i) :=
  coefficientFixedCoordinateEquiv_comp basis aug 1 bound pointLift squareLift

-- The substituted square at 1+ε has infinitesimal coefficient 2, not 0 or 1.
example : (S.tensorEval W (0 : E) (classifier composed 0)).snd = 2 := by
  have h := coefficientFixedCoordinateEquiv_apply basis aug 1 bound composed (0 : Fin 1)
  change classifier composed 0 = pointLift.val (squareLift.val x) at h
  rw [h, square_x, map_pow, point_x, map_pow]
  change ((S.tensorEval W (0 : E) ((1 : S) ⊗ₜ[ℝ] value)) ^ 2).snd = 2
  rw [Subalgebra.tensorEval_tmul]
  norm_num [value, pow_two]

private def discard : W →ₐ[ℝ] W :=
  (TrivSqZeroExt.inlAlgHom ℝ ℝ ℝ).comp (TrivSqZeroExt.fstHom ℝ ℝ ℝ)

private def changing : A →ₐ[ℝ] A := Algebra.TensorProduct.map (AlgHom.id ℝ S) discard

-- A genuine algebra endomorphism is excluded because it sends 1⊗ε to zero.
example : ¬ ∃ φ : CoefficientFixedMap 1 1 W, φ.val = changing := by
  rintro ⟨φ, hφ⟩
  have h := AlgHom.congr_fun φ.property (ε : W)
  rw [hφ] at h
  change changing ((1 : S) ⊗ₜ[ℝ] (ε : W)) = (1 : S) ⊗ₜ[ℝ] (ε : W) at h
  have hz : discard (ε : W) = 0 := by simp [discard]
  rw [changing, Algebra.TensorProduct.map_tmul, hz, TensorProduct.tmul_zero] at h
  have he := congrArg (fun t : A ↦ (S.tensorEval W (0 : E) t).snd) h
  simp at he

end CartesianCoefficientFixedMapsTest
