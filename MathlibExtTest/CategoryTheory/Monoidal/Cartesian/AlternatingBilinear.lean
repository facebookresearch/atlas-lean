/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.AlternatingBilinear
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
The determinant of two integer vectors is defined independently as a pointwise alternating
map and as a map out of the binary Cartesian product. The two stages are distinguished by
unequal nonzero determinants; interchanging the vectors reverses their signs.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj RingObj CommRingObj ModuleObj

namespace NaturalAlternatingBilinearTest

open ModuleObjCat

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev Plane := Fin 2 → ℤ

private theorem typeExt {A B : Type} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

private instance : ModuleObj (C := Type) ℤ Plane where
  toAddGrpObj := inferInstance
  toIsCommAddMonObj := inferInstance
  smul := ↾fun p ↦ p.1 • p.2
  one_smul := typeExt fun p ↦ one_smul ℤ p.2
  mul_smul := typeExt fun p ↦ mul_smul p.1.1 p.1.2 p.2
  smul_add := typeExt fun p ↦ smul_add p.1 p.2.1 p.2.2
  add_smul := typeExt fun p ↦ add_smul p.1.1 p.1.2 p.2

private abbrev M : ModuleObjCat (C := Type) ℤ := ⟨Plane⟩

private def rows (T : Type) : (T ⟶ Plane) →ₗ[(T ⟶ ℤ)] (Fin 2 → (T ⟶ ℤ)) where
  toFun x j := ↾fun t ↦ x t j
  map_add' _ _ := funext fun _ ↦ typeExt fun _ ↦ rfl
  map_smul' _ _ := funext fun _ ↦ typeExt fun _ ↦ rfl

private def detStage (T : Type) : (T ⟶ Plane) [⋀^Fin 2]→ₗ[(T ⟶ ℤ)] (T ⟶ ℤ) :=
  Matrix.detRowAlternating.compLinearMap (rows T)

private def detAt (x y : Plane) : ℤ := x 0 * y 1 - x 1 * y 0

private theorem detStage_read {T : Type} (x : Fin 2 → (T ⟶ Plane)) (t : T) :
    detStage T x t = detAt (x 0 t) (x 1 t) := by
  unfold detStage
  rw [AlternatingMap.compLinearMap_apply]
  change (Matrix.det (Matrix.of fun i j ↦ rows T (x i) j) : T ⟶ ℤ) t = _
  rw [Matrix.det_fin_two]
  rfl

private def determinantFamily : NaturalAlternatingBilinearForm M where
  app := detStage
  naturality q x := by
    apply typeExt
    intro t
    change detStage _ x (q t) = detStage _ (fun i ↦ q ≫ x i) t
    rw [detStage_read, detStage_read]
    rfl

private def detArrow : Plane ⊗ Plane ⟶ (ℤ : Type) := ↾fun p ↦ detAt p.1 p.2

private theorem detArrow_laws : IsAlternatingBilinearArrow M detArrow := by
  constructor
  · intro T x x' y
    apply typeExt
    intro t
    change detAt (x t + x' t) (y t) = detAt (x t) (y t) + detAt (x' t) (y t)
    simp only [detAt, Pi.add_apply]
    ring
  · intro T x y y'
    apply typeExt
    intro t
    change detAt (x t) (y t + y' t) = detAt (x t) (y t) + detAt (x t) (y' t)
    simp only [detAt, Pi.add_apply]
    ring
  · intro T r x y
    apply typeExt
    intro t
    change detAt (r t • x t) (y t) = r t * detAt (x t) (y t)
    simp only [detAt, Pi.smul_apply, smul_eq_mul]
    ring
  · intro T r x y
    apply typeExt
    intro t
    change detAt (x t) (r t • y t) = r t * detAt (x t) (y t)
    simp only [detAt, Pi.smul_apply, smul_eq_mul]
    ring
  · intro T x
    apply typeExt
    intro t
    change detAt (x t) (x t) = 0
    unfold detAt
    ring

private abbrev comparison := naturalAlternatingBilinearFormEquiv M
private abbrev recovered := comparison.symm ⟨detArrow, detArrow_laws⟩

private theorem forwardRead {T : Type} (x y : T ⟶ Plane) (t : T) :
    (lift x y ≫ (comparison determinantFamily).val) t = detAt (x t) (y t) := by
  change detStage _ ![fst Plane Plane, snd Plane Plane] (x t, y t) = _
  rw [detStage_read]
  rfl

private theorem inverseRead {T : Type} (x y : T ⟶ Plane) (t : T) :
    recovered.app T ![x, y] t = detAt (x t) (y t) := rfl

private def firstVector : Bool ⟶ Plane := ↾fun b ↦ if b then ![1, 4] else ![2, 3]
private def secondVector : Bool ⟶ Plane := ↾fun b ↦ if b then ![3, 2] else ![5, 7]
private def flip : Bool ⟶ Bool := ↾Bool.not

example : ((lift firstVector secondVector ≫ (comparison determinantFamily).val) false,
    (lift firstVector secondVector ≫ (comparison determinantFamily).val) true) = (-1, -10) := by
  rw [forwardRead, forwardRead]
  decide

example : (recovered.app Bool ![firstVector, secondVector] false,
    recovered.app Bool ![firstVector, secondVector] true) = (-1, -10) := by
  rw [inverseRead, inverseRead]
  decide

example : ((lift (flip ≫ firstVector) (flip ≫ secondVector) ≫ (comparison determinantFamily).val)
    false, (lift (flip ≫ firstVector) (flip ≫ secondVector) ≫ (comparison determinantFamily).val)
    true) = (-10, -1) := by
  rw [forwardRead, forwardRead]
  decide

example : (recovered.app Bool ![flip ≫ firstVector, flip ≫ secondVector] false,
    recovered.app Bool ![flip ≫ firstVector, flip ≫ secondVector] true) = (-10, -1) := by
  rw [inverseRead, inverseRead]
  decide

example : ((lift (flip ≫ secondVector) (flip ≫ firstVector) ≫ (comparison determinantFamily).val)
    false, (lift (flip ≫ secondVector) (flip ≫ firstVector) ≫ (comparison determinantFamily).val)
    true) = (10, 1) := by
  rw [forwardRead, forwardRead]
  decide

example : (recovered.app Bool ![flip ≫ secondVector, flip ≫ firstVector] false,
    recovered.app Bool ![flip ≫ secondVector, flip ≫ firstVector] true) = (10, 1) := by
  rw [inverseRead, inverseRead]
  decide

example (b : Bool) : (lift firstVector firstVector ≫ (comparison determinantFamily).val) b = 0 ∧
    recovered.app Bool ![firstVector, firstVector] b = 0 := by
  rw [forwardRead, inverseRead, detAt]
  simp [mul_comm]

example {T U : Type} (q : U ⟶ T) (x : Fin 2 → (T ⟶ Plane)) :
    q ≫ recovered.app T x = recovered.app U (fun i ↦ q ≫ x i) := recovered.naturality q x

end NaturalAlternatingBilinearTest

namespace AlternatingBilinearCharTwoTest

open ModuleObjCat

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev F₂ := ZMod 2
private abbrev regularTwo : ModuleObjCat (C := Type) F₂ := ModuleObjCat.regular F₂
private abbrev productPairing : regularTwo.X ⊗ regularTwo.X ⟶ (F₂ : Type) :=
  MonObj.mul (X := F₂)

-- The original regular scalar action makes multiplication separately linear.
example {T : Type} (r : T ⟶ F₂) (x x' y y' : T ⟶ regularTwo.X) :
    lift (x + x') y ≫ productPairing = (lift x y ≫ productPairing) +
      (lift x' y ≫ productPairing) ∧
    lift x (y + y') ≫ productPairing = (lift x y ≫ productPairing) +
      (lift x y' ≫ productPairing) ∧
    lift (r • x) y ≫ productPairing = r • (lift x y ≫ productPairing) ∧
    lift x (r • y) ≫ productPairing = r • (lift x y ≫ productPairing) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ConcreteCategory.ext_apply
    intro t
    let a : F₂ := x t
    let a' : F₂ := x' t
    let b : F₂ := y t
    change (a + a') * b = a * b + a' * b
    exact add_mul _ _ _
  · apply ConcreteCategory.ext_apply
    intro t
    let a : F₂ := x t
    let b : F₂ := y t
    let b' : F₂ := y' t
    change a * (b + b') = a * b + a * b'
    exact mul_add _ _ _
  · apply ConcreteCategory.ext_apply
    intro t
    let c : F₂ := r t
    let a : F₂ := x t
    let b : F₂ := y t
    change (c * a) * b = c * (a * b)
    exact mul_assoc _ _ _
  · apply ConcreteCategory.ext_apply
    intro t
    let c : F₂ := r t
    let a : F₂ := x t
    let b : F₂ := y t
    change a * (c * b) = c * (a * b)
    exact mul_left_comm _ _ _

-- Swapping the inputs is literally negation of the pairing.
example : (β_ regularTwo.X regularTwo.X).hom ≫ productPairing = -productPairing := by
  apply ConcreteCategory.ext_apply
  intro p
  let a : F₂ := p.1
  let b : F₂ := p.2
  change b * a = -(a * b)
  rw [ZMod.neg_eq_self_mod_two, mul_comm]

private def unitVector : PUnit ⟶ regularTwo.X := ↾fun _ ↦ (1 : F₂)

example : (lift unitVector unitVector ≫ productPairing) PUnit.unit = (1 : F₂) := by
  decide

example : ¬ ∃ a : NaturalAlternatingBilinearForm regularTwo,
    (naturalAlternatingBilinearFormEquiv regularTwo a).val = productPairing := by
  rintro ⟨a, h⟩
  have hz := (naturalAlternatingBilinearFormEquiv regularTwo a).property.diagonal unitVector
  rw [h] at hz
  have ha := ConcreteCategory.congr_hom hz PUnit.unit
  change (1 : F₂) * 1 = 0 at ha
  exact (by decide : (1 : F₂) * 1 ≠ 0) ha

end AlternatingBilinearCharTwoTest
