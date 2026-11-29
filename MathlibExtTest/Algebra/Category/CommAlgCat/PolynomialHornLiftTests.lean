/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Category.CommAlgCat.PolynomialHornLift
import MathlibExt.Algebra.Category.CommAlgCat.PolynomialResolution
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Prescribed polynomial horn faces in characteristic six

The two degree-zero words [X]² and [X²] have the same augmentation in k[X],
but free evaluation distinguishes them as4 and2. Each is prescribed as the
nonmissing face of an actual polynomial horn lift, with polynomial variables
in Type1. The returned face values remain4 and2 and both augmentations evaluate
to1. The interior lift is used only through its earned face and augmentation laws.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat
open scoped Simplicial

namespace PolynomialHornLiftTests

private abbrev k := ZMod 6
private abbrev A : CommAlgCat.{0} k := (free.{0, 0} k).obj (Fin 1)
private abbrev x : A := MvPolynomial.X (0 : Fin 1)
private abbrev Q := polynomialResolution.{0, 0} k A
private abbrev target : Over ((SimplicialObject.const (CommAlgCat.{0} k)).obj A) :=
  Over.mk Q.hom
private abbrev Variables := ULift.{1} (Fin 1)
private abbrev variable : Variables := ULift.up 0
private abbrev point (a : A) : Q.left.obj (op ⦋0⦌) :=
  polynomialResolutionGenerator.{0, 0} k A 0 a
private abbrev ε₀ := Q.hom.app (op ⦋0⦌)
private abbrev ε₁ := Q.hom.app (op ⦋1⦌)

private def evaluation : A →ₐ[k] k := MvPolynomial.aeval (fun _ => 1)
private def freeEvaluation : Q.left.obj (op ⦋0⦌) →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : A => (2 : k))).comp
    (polynomialResolutionObjIso.{0, 0} k A 0).hom.hom

private theorem point_augmentation (a : A) : ε₀.hom (point a) = a :=
  polynomialResolution_augmentation_zero_generator.{0, 0} k A a
private theorem point_value (a : A) : freeEvaluation (point a) = 2 := by
  change (MvPolynomial.aeval (fun _ : A => (2 : k)))
    ((polynomialResolutionObjIso.{0, 0} k A 0).hom.hom (point a)) = _
  rw [polynomialResolutionObjIso_hom_generator]
  exact MvPolynomial.aeval_X _ _

private def α : MvPolynomial Variables k →ₐ[k] A :=
  MvPolynomial.aeval (fun _ => x ^ 2)
private def powerFace : MvPolynomial Variables k →ₐ[k] Q.left.obj (op ⦋0⦌) :=
  MvPolynomial.aeval (fun _ => (point x) ^ 2)
private def variableFace : MvPolynomial Variables k →ₐ[k] Q.left.obj (op ⦋0⦌) :=
  MvPolynomial.aeval (fun _ => point (x ^ 2))

private theorem power_augmentation : ε₀.hom.comp powerFace = α := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, powerFace, α, MvPolynomial.aeval_X,
    map_pow, point_augmentation]
private theorem variable_augmentation : ε₀.hom.comp variableFace = α := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [AlgHom.comp_apply, variableFace, α, MvPolynomial.aeval_X,
    point_augmentation]

private def powerFaces (j : Fin 2) (_ : j ≠ 0) := powerFace
private def variableFaces (j : Fin 2) (_ : j ≠ 0) := variableFace
private theorem power_augmentations (j : Fin 2) (hj : j ≠ 0) :
    ε₀.hom.comp (powerFaces j hj) = α := power_augmentation
private theorem variable_augmentations (j : Fin 2) (hj : j ≠ 0) :
    ε₀.hom.comp (variableFaces j hj) = α := variable_augmentation

private abbrev powerLift := PolynomialHornLift.lift k A target Variables 0 0 α powerFaces
  (by trivial) power_augmentations
private abbrev variableLift := PolynomialHornLift.lift k A target Variables 0 0 α variableFaces
  (by trivial) variable_augmentations
private abbrev returnedPower := powerLift (MvPolynomial.X variable)
private abbrev returnedVariable := variableLift (MvPolynomial.X variable)

private theorem power_lift_face :
    (Q.left.δ (1 : Fin 2)).hom returnedPower = (point x) ^ 2 := by
  have h := AlgHom.congr_fun
    (PolynomialHornLift.lift_faces k A target Variables 0 0 α powerFaces (by trivial)
      power_augmentations (1 : Fin 2) (by decide)) (MvPolynomial.X variable)
  exact h.trans (MvPolynomial.aeval_X (fun _ : Variables => (point x) ^ 2) variable)
private theorem variable_lift_face :
    (Q.left.δ (1 : Fin 2)).hom returnedVariable = point (x ^ 2) := by
  have h := AlgHom.congr_fun
    (PolynomialHornLift.lift_faces k A target Variables 0 0 α variableFaces (by trivial)
      variable_augmentations (1 : Fin 2) (by decide)) (MvPolynomial.X variable)
  exact h.trans (MvPolynomial.aeval_X (fun _ : Variables => point (x ^ 2)) variable)
private theorem power_lift_augmentation : ε₁.hom returnedPower = x ^ 2 := by
  have h := AlgHom.congr_fun
    (PolynomialHornLift.lift_augmentation k A target Variables 0 0 α powerFaces (by trivial)
      power_augmentations) (MvPolynomial.X variable)
  exact h.trans (MvPolynomial.aeval_X (fun _ : Variables => x ^ 2) variable)
private theorem variable_lift_augmentation : ε₁.hom returnedVariable = x ^ 2 := by
  have h := AlgHom.congr_fun
    (PolynomialHornLift.lift_augmentation k A target Variables 0 0 α variableFaces (by trivial)
      variable_augmentations) (MvPolynomial.X variable)
  exact h.trans (MvPolynomial.aeval_X (fun _ : Variables => x ^ 2) variable)

example : freeEvaluation ((point x) ^ 2) = (4 : k) := by
  rw [map_pow, point_value]
  norm_num
example : freeEvaluation (point (x ^ 2)) = (2 : k) := point_value _
example : (point x) ^ 2 ≠ point (x ^ 2) := by
  intro h
  have hv := congrArg freeEvaluation h
  rw [map_pow, point_value, point_value] at hv
  norm_num at hv
example : freeEvaluation ((Q.left.δ (1 : Fin 2)).hom returnedPower) = (4 : k) := by
  rw [power_lift_face, map_pow, point_value]
  norm_num
example : freeEvaluation ((Q.left.δ (1 : Fin 2)).hom returnedVariable) = (2 : k) := by
  rw [variable_lift_face, point_value]
example : evaluation (ε₁.hom returnedPower) = (1 : k) := by
  rw [power_lift_augmentation, map_pow]
  norm_num [evaluation, x]
example : evaluation (ε₁.hom returnedVariable) = (1 : k) := by
  rw [variable_lift_augmentation, map_pow]
  norm_num [evaluation, x]
example : returnedPower ≠ 0 := by
  intro h
  have hv := congrArg (fun z => evaluation (ε₁.hom z)) h
  rw [power_lift_augmentation, map_zero, map_zero, map_pow] at hv
  norm_num [evaluation, x] at hv
example : returnedVariable ≠ 0 := by
  intro h
  have hv := congrArg (fun z => evaluation (ε₁.hom z)) h
  rw [variable_lift_augmentation, map_zero, map_zero, map_pow] at hv
  norm_num [evaluation, x] at hv

end PolynomialHornLiftTests

end
