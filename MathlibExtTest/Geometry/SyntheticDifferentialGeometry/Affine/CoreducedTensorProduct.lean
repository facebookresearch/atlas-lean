/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedTensorProduct
import Mathlib.Tactic.NormNum

/-!
# Tensor-product shape at a nonreduced real stage

Two differently ordered maps into `ℝ × ℝ[ε]` are combined by the native tensor coproduct.
The mixed tensor has two distinct real body coordinates even after applying shape. A
noncoreduced augmented factor also obstructs coreducedness of its tensor product.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine
open scoped TensorProduct

private abbrev Pair := CommAlgCat.of ℝ (ℝ × ℝ)
private abbrev Space := CommAlgCat.of ℝ (ℝ × DualNumber ℝ)
private abbrev Disk := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev Tensor := CommAlgCat.of ℝ (Pair ⊗[ℝ] Pair)

private def ordered : Pair ⟶ Space := ofHom ((AlgHom.fst ℝ ℝ ℝ).prod
  ((Algebra.ofId ℝ (DualNumber ℝ)).comp (AlgHom.snd ℝ ℝ ℝ)))

private def swapped : Pair ⟶ Space := ofHom ((AlgHom.snd ℝ ℝ ℝ).prod
  ((Algebra.ofId ℝ (DualNumber ℝ)).comp (AlgHom.fst ℝ ℝ ℝ)))

private def combine : Tensor ⟶ Space := ofHom
  (Algebra.TensorProduct.lift ordered.hom swapped.hom (fun _ _ ↦ Commute.all _ _))

private def body : Space ⟶ Pair := ofHom ((AlgHom.fst ℝ ℝ (DualNumber ℝ)).prod
  ((TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp (AlgHom.snd ℝ ℝ (DualNumber ℝ))))

private def marker : Tensor := ((2, 3) : Pair) ⊗ₜ[ℝ] ((5, 7) : Pair)

private def reducedPoint : Tensor ⟶ (reductionFunctor ℝ).obj Space :=
  ((shapeUnit.app (uliftYoneda.{1}.obj (op Tensor))).app (op (op Space))
    (ULift.up combine.op)).down.unop

private theorem body_read (x : Tensor) :
    reductionLift body (reducedPoint x) = body (combine x) := by
  change reductionLift body (Ideal.Quotient.mk (nilradical Space) (combine x)) = _
  exact reductionLift_mk body _

example : reductionLift body (reducedPoint
    (Algebra.TensorProduct.includeLeft (R := ℝ) (S := ℝ) (B := Pair)
      ((2, 3) : Pair))) = (2, 3) := by
  rw [body_read, Algebra.TensorProduct.includeLeft_apply]
  change body (Algebra.TensorProduct.lift ordered.hom swapped.hom
    (fun _ _ ↦ Commute.all _ _) (((2, 3) : Pair) ⊗ₜ[ℝ] (1 : Pair))) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

example : reductionLift body (reducedPoint
    (Algebra.TensorProduct.includeRight (R := ℝ) (A := Pair) ((5, 7) : Pair))) = (7, 5) := by
  rw [body_read, Algebra.TensorProduct.includeRight_apply]
  change body (Algebra.TensorProduct.lift ordered.hom swapped.hom
    (fun _ _ ↦ Commute.all _ _) ((1 : Pair) ⊗ₜ[ℝ] ((5, 7) : Pair))) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

example : reductionLift body (reducedPoint marker) = (14, 15) := by
  rw [body_read]
  change body (Algebra.TensorProduct.lift ordered.hom swapped.hom
    (fun _ _ ↦ Commute.all _ _) (((2, 3) : Pair) ⊗ₜ[ℝ] ((5, 7) : Pair))) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change ((2 : ℝ) * 7, (3 : ℝ) * 5) = (14, 15)
  norm_num

example : reductionLift body
    ((reductionUnit ℝ).app Space (ordered ((2, 3) : Pair)) *
      (reductionUnit ℝ).app Space (swapped ((5, 7) : Pair))) = (14, 15) := by
  let u := (reductionUnit ℝ).app Space (ordered ((2, 3) : Pair))
  let v := (reductionUnit ℝ).app Space (swapped ((5, 7) : Pair))
  calc
    reductionLift body (u * v) = reductionLift body u * reductionLift body v :=
      map_mul (reductionLift body).hom u v
    _ = (14, 15) := by
      have hu : reductionLift body u = body (ordered ((2, 3) : Pair)) := reductionLift_mk body _
      have hv : reductionLift body v = body (swapped ((5, 7) : Pair)) := reductionLift_mk body _
      rw [hu, hv]
      change ((2 : ℝ) * 7, (3 : ℝ) * 5) = (14, 15)
      norm_num

example : reducedPoint marker =
    (reductionUnit ℝ).app Space (ordered ((2, 3) : Pair)) *
      (reductionUnit ℝ).app Space (swapped ((5, 7) : Pair)) :=
  shapeUnit_yoneda_tensor_lift_tmul.{1} Pair Pair Space ordered swapped (2, 3) (5, 7)

example : ¬ IsReduced Space := by
  intro h
  let := h
  have hnil : IsNilpotent ((0, DualNumber.eps) : Space) :=
    ⟨2, Prod.ext (zero_pow (by decide)) DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg (fun x : Space ↦ x.2.snd) (IsReduced.eq_zero _ hnil))

private def diskAug : Disk ⟶ CommAlgCat.of ℝ ℝ := ofHom (TrivSqZeroExt.fstHom ℝ ℝ ℝ)
private def pairAug : Pair ⟶ CommAlgCat.of ℝ ℝ := ofHom (AlgHom.snd ℝ ℝ ℝ)
private def scalarEnd : Disk ⟶ Disk := diskAug ≫ ofHom (Algebra.ofId ℝ (DualNumber ℝ))

private theorem diskUnitNotIso : ¬ IsIso (shapeUnit.app dualNumberDisk.{1}) := by
  intro h
  let U : Locusᵒᵖ := op (op Disk)
  have hU : IsIso ((shapeUnit.app dualNumberDisk.{1}).app U) := inferInstance
  have same : (shapeUnit.app dualNumberDisk.{1}).app U (ULift.up (𝟙 Disk).op) =
      (shapeUnit.app dualNumberDisk.{1}).app U (ULift.up scalarEnd.op) :=
    (shapedDisk_subsingleton U).elim _ _
  have e := ((isIso_iff_bijective _).mp hU).1 same
  exact one_ne_zero (congrArg
    (fun z : dualNumberDisk.{1}.obj U ↦ (z.down.unop DualNumber.eps).snd) e)

example : ¬ IsIso (shapeUnit.app (uliftYoneda.{1}.obj
    (op (CommAlgCat.of ℝ (Disk ⊗[ℝ] Pair))))) :=
  fun h ↦ diskUnitNotIso ((isIso_shapeUnit_yoneda_tensor_iff.{1} Disk Pair diskAug pairAug).mp h).1
