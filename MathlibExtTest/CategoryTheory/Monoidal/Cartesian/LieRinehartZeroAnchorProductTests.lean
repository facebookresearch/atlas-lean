/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartZeroAnchorProduct
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.Ring

/-!
The product of two affine Lie algebras over `ℤ` with zero anchor has two independently
nonabelian bracket coordinates.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.LieRinehartObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

noncomputable section

namespace LieRinehartZeroAnchorProductTest

private lemma typeExt {X Y : Type} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

local instance typeRing (S : Type) [CommRing S] : CommRingObj (C := Type) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := typeExt fun p ↦ _root_.zero_add p.2
  add_zero := typeExt fun p ↦ _root_.add_zero p.1
  add_assoc := typeExt fun p ↦ _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := typeExt fun x ↦ neg_add_cancel x
  right_neg := typeExt fun x ↦ add_neg_cancel x
  add_comm := typeExt fun p ↦ _root_.add_comm p.2 p.1
  one_mul := typeExt fun p ↦ _root_.one_mul p.2
  mul_one := typeExt fun p ↦ _root_.mul_one p.1
  mul_assoc := typeExt fun p ↦ _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := typeExt fun p ↦ _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := typeExt fun p ↦ _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := typeExt fun p ↦ _root_.mul_comm p.2 p.1

@[instance_reducible]
private def typeModule (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] :
    ModuleObj (C := Type) A V where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  smul := ↾fun p ↦ p.1 • p.2
  zero_add := typeExt fun p ↦ _root_.zero_add p.2
  add_zero := typeExt fun p ↦ _root_.add_zero p.1
  add_assoc := typeExt fun p ↦ _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := typeExt fun x ↦ neg_add_cancel x
  right_neg := typeExt fun x ↦ add_neg_cancel x
  add_comm := typeExt fun p ↦ _root_.add_comm p.2 p.1
  one_smul := typeExt fun p ↦ _root_.one_smul A p.2
  mul_smul := typeExt fun p ↦ mul_smul p.1.1 p.1.2 p.2
  smul_add := typeExt fun p ↦ _root_.smul_add p.1 p.2.1 p.2.2
  add_smul := typeExt fun p ↦ _root_.add_smul p.1.1 p.1.2 p.2

private abbrev typeCarrier (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] :
    ModuleObjCat (C := Type) A where
  X := V
  moduleObj := typeModule A V

private def linear {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (f : V →ₗ[A] W) : typeCarrier A V ⟶ typeCarrier A W :=
  ModuleObjCat.Hom.ofPointLaws (↾f) (fun x y ↦ typeExt fun t ↦ f.map_add (x t) (y t))
    (fun a x ↦ typeExt fun t ↦ f.map_smul (a t) (x t))

private abbrev base : (ℤ : Type) ⟶ ℤ := 𝟙 _
private abbrev V := ℤ × ℤ

private def br (a b : V) : V := (0, a.1 * b.2 - b.1 * a.2)

private lemma br_add_left (a b c : V) : br (a + b) c = br a c + br b c := by
  ext <;> simp [br]; ring

private lemma br_add_right (a b c : V) : br a (b + c) = br a b + br a c := by
  ext <;> simp [br]; ring

private lemma br_jacobi (a b c : V) : br a (br b c) = br (br a b) c + br b (br a c) := by
  ext <;> simp [br]; ring

private lemma br_smul (a b : V) (r : ℤ) : br a (r • b) = r • br a b + 0 • b := by
  ext <;> simp [br, zsmul_eq_mul]; ring

local instance : ModuleObj (C := Type) ℤ V := typeModule ℤ V

private abbrev affine : LieRinehartObjCat base where
  carrier := typeCarrier ℤ V
  bracket := ↾fun p ↦ br p.1 p.2
  anchor := 0
  laws :=
    { add_lie := fun x y z ↦ typeExt fun t ↦ br_add_left (x t) (y t) (z t)
      lie_add := fun x y z ↦ typeExt fun t ↦ br_add_right (x t) (y t) (z t)
      lie_self := fun x ↦ typeExt fun t ↦ by change br (x t) (x t) = 0; simp [br]
      leibniz_lie := fun x y z ↦ typeExt fun t ↦ br_jacobi (x t) (y t) (z t)
      anchor_add_left := fun _ _ _ ↦ typeExt fun _ ↦ (zero_add (0 : ℤ)).symm
      anchor_add_right := fun _ _ _ ↦ typeExt fun _ ↦ (zero_add (0 : ℤ)).symm
      anchor_leibniz_lie := fun _ _ _ ↦ typeExt fun _ ↦ (zero_add (0 : ℤ)).symm
      anchor_smul_left := fun a _ _ ↦ typeExt fun t ↦ (mul_zero (a t)).symm
      anchor_mul := fun _ a b ↦ typeExt fun t ↦ by
        change (0 : ℤ) = a t * 0 + 0 * b t
        simp
      lie_smul := fun x y a ↦ typeExt fun t ↦ br_smul (x t) (y t) (a t)
      anchor_algebraMap := fun _ _ ↦ typeExt fun _ ↦ rfl }

private def first : typeCarrier ℤ (V × V) ⟶ affine.carrier := linear (LinearMap.fst ℤ V V)
private def second : typeCarrier ℤ (V × V) ⟶ affine.carrier := linear (LinearMap.snd ℤ V V)

private def carrierProduct : IsLimit (BinaryFan.mk first.hom second.hom) :=
  Types.binaryProductLimit V V

private theorem anchorZero : affine.anchor = 0 := rfl

private abbrev productLie := ofCarrierProduct first second carrierProduct anchorZero anchorZero
private abbrev proj₁ := productFst first second carrierProduct anchorZero anchorZero
private abbrev proj₂ := productSnd first second carrierProduct anchorZero anchorZero
private def limiting : IsLimit (BinaryFan.mk proj₁ proj₂) :=
  isLimit_carrierProductFan first second carrierProduct anchorZero anchorZero

example : proj₁.linear.hom ((2, 3), (5, 7)) = (2, 3) := rfl
example : proj₂.linear.hom ((2, 3), (5, 7)) = (5, 7) := rfl

private abbrev x : Unit ⟶ V × V := ↾fun _ ↦ ((2, 3), (5, 7))
private abbrev y : Unit ⟶ V × V := ↾fun _ ↦ ((1, 4), (2, 6))

example : proj₁.linear.hom (productLie.bracket (x (), y ())) = (0, 5) :=
  ConcreteCategory.congr_hom (productBracket_fst first second carrierProduct x y) ()

example : proj₂.linear.hom (productLie.bracket (x (), y ())) = (0, 16) :=
  ConcreteCategory.congr_hom (productBracket_snd first second carrierProduct x y) ()

private def negateSecond : affine ⟶ affine :=
  Hom.ofPointLaws (linear (LinearMap.prod (LinearMap.fst ℤ ℤ ℤ) (-(LinearMap.snd ℤ ℤ ℤ))))
    (fun _ x y ↦ typeExt fun t ↦ by
      change ((0 : ℤ), -(br (x t) (y t)).2) = br ((x t).1, -(x t).2) ((y t).1, -(y t).2)
      ext <;> simp [br]; ring)
    (fun _ _ _ ↦ typeExt fun _ ↦ rfl)

private def actualLift : affine ⟶ productLie :=
  BinaryFan.IsLimit.lift limiting (𝟙 affine) negateSecond

example : actualLift.linear.hom (2, 3) = ((2, 3), (2, -3)) := by
  have h₁ : actualLift ≫ proj₁ = 𝟙 affine := BinaryFan.IsLimit.lift_fst limiting _ _
  have h₂ : actualLift ≫ proj₂ = negateSecond := BinaryFan.IsLimit.lift_snd limiting _ _
  exact Prod.ext
    (congrArg (fun f : affine ⟶ affine ↦ f.linear.hom (2, 3)) h₁)
    (congrArg (fun f : affine ⟶ affine ↦ f.linear.hom (2, 3)) h₂)

#print axioms LieRinehartObjCat.ofCarrierProduct
#print axioms LieRinehartObjCat.isLimit_carrierProductFan

end LieRinehartZeroAnchorProductTest
