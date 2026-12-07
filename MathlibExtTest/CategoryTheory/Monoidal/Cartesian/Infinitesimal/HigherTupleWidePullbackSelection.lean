/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelection
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing
import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing

/-!
# Repeated labels over a wide pullback of residue rings

The source factors `(4,8)` and `(12,16)` have common base `(4,0)`. Selecting the
first coordinate three times drops the second one and retains a nonzero mixed product
between two different output positions in the first factor.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleWidePullbackSelectionTest

open HigherTupleWidePullbackRingTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private def labels : Fin 3 → Fin 2 := fun _ ↦ 0
private def baseVal (j : Fin 2) : Base := ![4, 0] j
private def factorVal (i j : Fin 2) : Factor := ![![4, 8], ![12, 16]] i j
private theorem baseCube : ∀ i j l, baseVal i * baseVal j * baseVal l = 0 := by decide
private theorem factorCube : ∀ a i j l, factorVal a i * factorVal a j * factorVal a l = 0 :=
  by decide
private theorem compatible : ∀ i j, quotient (factorVal i j) = baseVal j := by decide

private abbrev targetArrows (I : Type) := fun i ↦ map 2 3 (f I i)
private abbrev targetDiagram (I : Type) := WidePullbackShape.wideCospan
  (higherInfinitesimalsTuple Base 2 3) (fun _ : I ↦ higherInfinitesimalsTuple Factor 2 3)
  (targetArrows I)
private abbrev src (I : Type) : WidePullbackCone (tupleArrows I) :=
  limit.cone (tupleDiagram I)
private abbrev dst (I : Type) : WidePullbackCone (targetArrows I) :=
  limit.cone (targetDiagram I)
private abbrev targetComparison (I : Type) :=
  widePullbackRingIso 2 3 (f I) (b I) (p I) (condition I) (carrierLimit I)
    (dst I) (limit.isLimit (targetDiagram I))

private def selectedConeMap (I : Type) : (src I).pt ⟶ (dst I).pt :=
  WidePullbackCone.IsLimit.lift (limit.isLimit (targetDiagram I))
    ((src I).base ≫ select Base 2 labels) (fun i ↦ (src I).π i ≫ select Factor 2 labels)
    (fun i ↦ by
      have h : tupleArrows I i ≫ select Base 2 labels =
          select Factor 2 labels ≫ targetArrows I i := map_select 2 2 (f I i) labels
      rw [Category.assoc, ← h, ← Category.assoc, (src I).condition])

private theorem target_base (I : Type) : (targetComparison I).hom ≫ (dst I).base =
    map 2 3 (b I) := by
  let cone := widePullbackRingCone 2 3 (f I) (b I) (p I) (condition I)
  change (limit.isLimit (targetDiagram I)).lift cone ≫ (dst I).base = _
  exact (limit.isLimit (targetDiagram I)).fac cone none

private theorem target_factor (I : Type) (i : I) : (targetComparison I).hom ≫ (dst I).π i =
    map 2 3 (p I i) := by
  let cone := widePullbackRingCone 2 3 (f I) (b I) (p I) (condition I)
  change (limit.isLimit (targetDiagram I)).lift cone ≫ (dst I).π i = _
  exact (limit.isLimit (targetDiagram I)).fac cone (some i)

section Readback
variable (I : Type) (x : Fin 2 → Base) (y : I → Fin 2 → Factor)
    (hx : ∀ j k l, x j * x k * x l = 0)
    (hy : ∀ i j k l, y i j * y i k * y i l = 0)
    (hc : ∀ i j, quotient (y i j) = x j)

private abbrev input := carrierPoint I x y hx hy hc
private def left : T ⟶ (dst I).pt :=
  input I x y hx hy hc ≫ select (carrier I : Type) 2 labels ≫ (targetComparison I).hom
private def right : T ⟶ (dst I).pt :=
  input I x y hx hy hc ≫ (comparison I).hom ≫ selectedConeMap I

private theorem left_base (j : Fin 3) :
    (left I x y hx hy hc ≫ (dst I).base ≫ coord Base 2 3 j) PUnit.unit = x (labels j) := by
  unfold left input
  simp only [Category.assoc]
  rw [← Category.assoc (targetComparison I).hom, target_base, map_coord, select_coord_assoc,
    carrierPoint, lift_coord_assoc, rawCoord_base]
  rfl

private theorem left_factor (i : I) (j : Fin 3) :
    (left I x y hx hy hc ≫ (dst I).π i ≫ coord Factor 2 3 j) PUnit.unit = y i (labels j) := by
  unfold left input
  simp only [Category.assoc]
  rw [← Category.assoc (targetComparison I).hom, target_factor, map_coord, select_coord_assoc,
    carrierPoint, lift_coord_assoc, rawCoord_π]
  rfl

private theorem right_base (j : Fin 3) :
    (right I x y hx hy hc ≫ (dst I).base ≫ coord Base 2 3 j) PUnit.unit = x (labels j) := by
  have he : selectedConeMap I ≫ (dst I).base = (src I).base ≫ select Base 2 labels :=
    WidePullbackCone.IsLimit.lift_base (limit.isLimit (targetDiagram I)) _ _ _
  unfold right
  simp only [Category.assoc]
  rw [← Category.assoc (selectedConeMap I), he, Category.assoc, select_coord]
  exact forwardBase I x y hx hy hc (labels j)

private theorem right_factor (i : I) (j : Fin 3) :
    (right I x y hx hy hc ≫ (dst I).π i ≫ coord Factor 2 3 j) PUnit.unit = y i (labels j) := by
  have he : selectedConeMap I ≫ (dst I).π i = (src I).π i ≫ select Factor 2 labels :=
    WidePullbackCone.IsLimit.lift_π (limit.isLimit (targetDiagram I)) _ _ _ i
  unfold right
  simp only [Category.assoc]
  rw [← Category.assoc (selectedConeMap I), he, Category.assoc, select_coord]
  exact forwardFactor I x y hx hy hc i (labels j)
end Readback

private abbrev leftPoint := left (Fin 2) baseVal factorVal baseCube factorCube compatible
private abbrev rightPoint := right (Fin 2) baseVal factorVal baseCube factorCube compatible
private abbrev rb (z : T ⟶ (dst (Fin 2)).pt) (j : Fin 3) : Base :=
  (z ≫ (dst (Fin 2)).base ≫ coord Base 2 3 j) PUnit.unit
private abbrev rf (z : T ⟶ (dst (Fin 2)).pt) (i : Fin 2) (j : Fin 3) : Factor :=
  (z ≫ (dst (Fin 2)).π i ≫ coord Factor 2 3 j) PUnit.unit

example : ¬ Function.Injective labels ∧ ¬ Function.Surjective labels := by
  constructor
  · intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (h rfl)
  · intro h
    obtain ⟨j, hj⟩ := h 1
    exact (by decide : (0 : Fin 2) ≠ 1) hj

example :
    (input (Fin 2) baseVal factorVal baseCube factorCube compatible ≫ (comparison (Fin 2)).hom ≫
      WidePullback.π (tupleArrows (Fin 2)) 0 ≫ coord Factor 2 2 1) PUnit.unit = 8 :=
  forwardFactor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 1

example : rb leftPoint 2 = 4 ∧ rf leftPoint 0 1 = 4 ∧ rf leftPoint 1 2 = 12 ∧
    rf leftPoint 0 0 * rf leftPoint 0 2 = 16 := by
  refine ⟨left_base (Fin 2) baseVal factorVal baseCube factorCube compatible 2,
    left_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 1,
    left_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 1 2, ?_⟩
  exact (congrArg₂ (· * ·)
    (left_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 0)
    (left_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 2)).trans (by decide)

example : rb rightPoint 2 = 4 ∧ rf rightPoint 0 1 = 4 ∧ rf rightPoint 1 2 = 12 ∧
    rf rightPoint 0 0 * rf rightPoint 0 2 = 16 := by
  refine ⟨right_base (Fin 2) baseVal factorVal baseCube factorCube compatible 2,
    right_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 1,
    right_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 1 2, ?_⟩
  exact (congrArg₂ (· * ·)
    (right_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 0)
    (right_factor (Fin 2) baseVal factorVal baseCube factorCube compatible 0 2)).trans (by decide)

example (I : Type) : select (carrier I : Type) 2 labels ≫ (targetComparison I).hom =
    (comparison I).hom ≫ selectedConeMap I :=
  widePullbackRingIso_select 2 2 3 (f I) (b I) (p I) (condition I) (carrierLimit I)
    (src I) (limit.isLimit (tupleDiagram I)) (dst I) (limit.isLimit (targetDiagram I)) labels

private def emptyValues (i : Fin 0) : Fin 2 → Factor := i.elim0

example :
    (left (Fin 0) baseVal emptyValues baseCube (fun i ↦ i.elim0) (fun i ↦ i.elim0) ≫
      (dst (Fin 0)).base ≫ coord Base 2 3 2) PUnit.unit = 4 ∧
    (right (Fin 0) baseVal emptyValues baseCube (fun i ↦ i.elim0) (fun i ↦ i.elim0) ≫
      (dst (Fin 0)).base ≫ coord Base 2 3 2) PUnit.unit = 4 :=
  ⟨left_base (Fin 0) baseVal emptyValues baseCube _ _ 2,
    right_base (Fin 0) baseVal emptyValues baseCube _ _ 2⟩

end HigherTupleWidePullbackSelectionTest
