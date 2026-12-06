/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartPullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.Ring

/-!
The two maps from the affine Lie algebra over `ℤ` to its abelian first coordinate have a
pullback with one shared coordinate and two independent bracket coordinates.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.LieRinehartObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

noncomputable section

namespace LieRinehartPullbackTest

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

private abbrev base : (ℤ : Type) ⟶ ℤ := 𝟙 _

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

private abbrev carrier (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] :
    ModuleObjCat (C := Type) A where
  X := V
  moduleObj := typeModule A V

private def linear {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (f : V →ₗ[A] W) : carrier A V ⟶ carrier A W :=
  ModuleObjCat.Hom.ofPointLaws (↾f) (fun x y ↦ typeExt fun t ↦ f.map_add (x t) (y t))
    (fun a x ↦ typeExt fun t ↦ f.map_smul (a t) (x t))

private abbrev V := ℤ × ℤ
private abbrev W := ℤ × (ℤ × ℤ)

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
local instance : ModuleObj (C := Type) ℤ ℤ := typeModule ℤ ℤ

private abbrev affine : LieRinehartObjCat base where
  carrier := carrier ℤ V
  bracket := ↾fun p ↦ br p.1 p.2
  anchor := 0
  laws :=
    { add_lie := fun x y z ↦ typeExt fun t ↦ br_add_left (x t) (y t) (z t)
      lie_add := fun x y z ↦ typeExt fun t ↦ br_add_right (x t) (y t) (z t)
      lie_self := fun x ↦ typeExt fun t ↦ by change br (x t) (x t) = 0; simp [br]
      leibniz_lie := fun x y z ↦ typeExt fun t ↦ br_jacobi (x t) (y t) (z t)
      anchor_add_left := fun _ _ _ ↦ typeExt fun _ ↦ by exact (zero_add (0 : ℤ)).symm
      anchor_add_right := fun _ _ _ ↦ typeExt fun _ ↦ by exact (zero_add (0 : ℤ)).symm
      anchor_leibniz_lie := fun _ _ _ ↦ typeExt fun _ ↦ by exact (zero_add (0 : ℤ)).symm
      anchor_smul_left := fun a _ _ ↦ typeExt fun t ↦ by exact (mul_zero (a t)).symm
      anchor_mul := fun _ a b ↦ typeExt fun t ↦ by
        change (0 : ℤ) = a t * 0 + 0 * b t
        simp
      lie_smul := fun x y a ↦ typeExt fun t ↦ br_smul (x t) (y t) (a t)
      anchor_algebraMap := fun _ _ ↦ typeExt fun _ ↦ rfl }

private abbrev abelian : LieRinehartObjCat base where
  carrier := carrier ℤ ℤ
  bracket := 0
  anchor := 0
  laws := IsLieRinehartAlgebra.zero base ℤ

private def toAbelian : affine ⟶ abelian :=
  Hom.ofPointLaws (linear (LinearMap.fst ℤ ℤ ℤ))
    (fun _ _ _ ↦ typeExt fun _ ↦ rfl) (fun _ _ _ ↦ typeExt fun _ ↦ rfl)

private def first : carrier ℤ W ⟶ affine.carrier := linear
  (LinearMap.prod (LinearMap.fst ℤ ℤ V) ((LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ V)))

private def second : carrier ℤ W ⟶ affine.carrier := linear
  (LinearMap.prod (LinearMap.fst ℤ ℤ V) ((LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ V)))

private theorem carrierPullback :
    IsPullback first.hom second.hom toAbelian.linear.hom toAbelian.linear.hom := by
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨h₁, h₂⟩
    change (a, b) = (d, e) at h₁
    change (a, c) = (d, f) at h₂
    have h₃ := congrArg (Prod.snd : V → ℤ) h₂
    exact Prod.ext (congrArg (Prod.fst : V → ℤ) h₁)
      (Prod.ext (congrArg (Prod.snd : V → ℤ) h₁) h₃)
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    exact ⟨(a, b, d), rfl, Prod.ext h rfl⟩

private abbrev pullbackLie := ofCarrierPullback first second carrierPullback
private abbrev proj₁ := pullbackFst first second carrierPullback
private abbrev proj₂ := pullbackSnd first second carrierPullback
private theorem limiting : IsPullback proj₁ proj₂ toAbelian toAbelian :=
  isPullback_ofCarrierPullback first second carrierPullback

example : proj₁.linear.hom (2, 3, 5) = (2, 3) := rfl

example : proj₂.linear.hom (2, 3, 5) = (2, 5) := rfl

example : ¬ ∃ w : W, proj₁.linear.hom w = (2, 3) ∧ proj₂.linear.hom w = (4, 5) := by
  rintro ⟨w, h₁, h₂⟩
  exact (by decide : (2 : ℤ) ≠ 4) ((congrArg Prod.fst h₁).symm.trans (congrArg Prod.fst h₂))

private def negateSecond : affine ⟶ affine :=
  Hom.ofPointLaws (linear
    (LinearMap.prod (LinearMap.fst ℤ ℤ ℤ) (-(LinearMap.snd ℤ ℤ ℤ))))
    (fun _ x y ↦ typeExt fun t ↦ by
      change ((0 : ℤ), -(br (x t) (y t)).2) = br ((x t).1, -(x t).2) ((y t).1, -(y t).2)
      ext <;> simp [br]; ring)
    (fun _ _ _ ↦ typeExt fun _ ↦ rfl)

private def testLift : affine ⟶ pullbackLie :=
  limiting.lift (𝟙 affine) negateSecond (hom_ext (typeExt fun _ ↦ rfl))

private theorem testLift_fst : testLift ≫ proj₁ = 𝟙 affine := limiting.lift_fst ..

private theorem testLift_snd : testLift ≫ proj₂ = negateSecond := limiting.lift_snd ..

example : testLift.linear.hom (2, 3) = (2, 3, -3) := by
  have h₁ : first.hom (testLift.linear.hom (2, 3)) = (2, 3) :=
    congrArg (fun f : affine ⟶ affine ↦ f.linear.hom (2, 3)) testLift_fst
  have h₂ : second.hom (testLift.linear.hom (2, 3)) = (2, -3) :=
    congrArg (fun f : affine ⟶ affine ↦ f.linear.hom (2, 3)) testLift_snd
  have h₃ := congrArg (Prod.snd : V → ℤ) h₂
  exact Prod.ext (congrArg (Prod.fst : V → ℤ) h₁)
    (Prod.ext (congrArg (Prod.snd : V → ℤ) h₁) h₃)

example : pullbackLie.bracket ((2, 3, 5), (1, 4, 7)) = (0, 5, 9) := by
  let x : Unit ⟶ pullbackLie.carrier.X := ↾fun _ ↦ (2, 3, 5)
  let y : Unit ⟶ pullbackLie.carrier.X := ↾fun _ ↦ (1, 4, 7)
  have h₁ : first.hom (pullbackLie.bracket ((2, 3, 5), (1, 4, 7))) = (0, 5) :=
    ConcreteCategory.congr_hom (pullbackBracket_fst first second carrierPullback x y) ()
  have h₂ : second.hom (pullbackLie.bracket ((2, 3, 5), (1, 4, 7))) = (0, 9) :=
    ConcreteCategory.congr_hom (pullbackBracket_snd first second carrierPullback x y) ()
  have h₃ := congrArg (Prod.snd : V → ℤ) h₂
  exact Prod.ext (congrArg (Prod.fst : V → ℤ) h₁)
    (Prod.ext (congrArg (Prod.snd : V → ℤ) h₁) h₃)

#print axioms LieRinehartObjCat.ofCarrierPullback
#print axioms LieRinehartObjCat.isPullback_ofCarrierPullback

end LieRinehartPullbackTest
