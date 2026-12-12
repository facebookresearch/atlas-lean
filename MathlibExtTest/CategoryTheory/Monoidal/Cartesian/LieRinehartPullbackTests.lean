/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartPullback
import Mathlib.Algebra.Polynomial.Derivation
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

section Polynomial

open Polynomial

private abbrev Poly := ℚ[X]
private abbrev Deriv := Derivation ℚ Poly Poly

private def polynomialBase : (ℚ : Type) ⟶ Poly := ↾(algebraMap ℚ Poly)

private instance : IsRingHom polynomialBase where
  zero_hom := typeExt fun _ ↦ map_zero (algebraMap ℚ Poly)
  add_hom := typeExt fun p ↦ map_add (algebraMap ℚ Poly) p.1 p.2
  one_hom := typeExt fun _ ↦ map_one (algebraMap ℚ Poly)
  mul_hom := typeExt fun p ↦ map_mul (algebraMap ℚ Poly) p.1 p.2

local instance : ModuleObj (C := Type) Poly Deriv := typeModule Poly Deriv

/-- The derivation algebra of `ℚ[X]` in linear coordinates, with its evaluation anchor. -/
private abbrev inCoordinates (e : Deriv ≃ₗ[Poly] Deriv) : LieRinehartObjCat polynomialBase where
  carrier := carrier Poly Deriv
  bracket := ↾fun p ↦ e.symm ⁅e p.1, e p.2⁆
  anchor := ↾fun p ↦ e p.1 p.2
  laws :=
    { add_lie := fun x y z ↦ typeExt fun t ↦ e.injective (by
        change e (e.symm ⁅e (x t + y t), e (z t)⁆) =
          e (e.symm ⁅e (x t), e (z t)⁆ + e.symm ⁅e (y t), e (z t)⁆)
        simpa only [map_add, e.apply_symm_apply] using
          LieRing.add_lie (e (x t)) (e (y t)) (e (z t)))
      lie_add := fun x y z ↦ typeExt fun t ↦ e.injective (by
        change e (e.symm ⁅e (x t), e (y t + z t)⁆) =
          e (e.symm ⁅e (x t), e (y t)⁆ + e.symm ⁅e (x t), e (z t)⁆)
        simpa only [map_add, e.apply_symm_apply] using
          LieRing.lie_add (e (x t)) (e (y t)) (e (z t)))
      lie_self := fun x ↦ typeExt fun t ↦ e.injective (by
        change e (e.symm ⁅e (x t), e (x t)⁆) = e 0
        simp)
      leibniz_lie := fun x y z ↦ typeExt fun t ↦ e.injective (by
        change e (e.symm ⁅e (x t), e (e.symm ⁅e (y t), e (z t)⁆)⁆) =
          e (e.symm ⁅e (e.symm ⁅e (x t), e (y t)⁆), e (z t)⁆ +
             e.symm ⁅e (y t), e (e.symm ⁅e (x t), e (z t)⁆)⁆)
        simpa only [map_add, e.apply_symm_apply] using
          LieRing.leibniz_lie (e (x t)) (e (y t)) (e (z t)))
      anchor_add_left := fun x y a ↦ typeExt fun t ↦ by
        change e (x t + y t) (a t) = e (x t) (a t) + e (y t) (a t)
        simp
      anchor_add_right := fun x a b ↦ typeExt fun t ↦ by
        change e (x t) (a t + b t) = e (x t) (a t) + e (x t) (b t)
        exact map_add (e (x t)) _ _
      anchor_leibniz_lie := fun x y a ↦ typeExt fun t ↦ by
        change e (x t) (e (y t) (a t)) =
          e (e.symm ⁅e (x t), e (y t)⁆) (a t) + e (y t) (e (x t) (a t))
        simp [Derivation.commutator_apply]
      anchor_smul_left := fun a b x ↦ typeExt fun t ↦ by
        change e (a t • x t) (b t) = a t * e (x t) (b t)
        simp [smul_eq_mul]
      anchor_mul := fun x a b ↦ typeExt fun t ↦ by
        change e (x t) (a t * b t) = a t * e (x t) (b t) + e (x t) (a t) * b t
        simp [smul_eq_mul, mul_comm (e (x t) (a t))]
      lie_smul := fun x y a ↦ typeExt fun t ↦ e.injective (by
        change e (e.symm ⁅e (x t), e (a t • y t)⁆) =
          e (a t • e.symm ⁅e (x t), e (y t)⁆ + e (x t) (a t) • y t)
        simpa only [e.map_add, e.map_smul, e.apply_symm_apply, Derivation.bracket_eq_fun] using
          (LieRinehartRing.leibniz_smul_right (e (x t)) (e (y t)) (a t)))
      anchor_algebraMap := fun x r ↦ typeExt fun t ↦ (e (x t)).map_algebraMap (r t) }

private abbrev ordinary := inCoordinates (LinearEquiv.refl Poly Deriv)
private abbrev reversed := inCoordinates (LinearEquiv.neg Poly (M := Deriv))

private abbrev polyLeft : ordinary ⟶ ordinary := 𝟙 ordinary

private def polyRight : reversed ⟶ ordinary :=
  Hom.ofPointLaws (linear (-(LinearMap.id : Deriv →ₗ[Poly] Deriv)))
    (fun _ x y ↦ typeExt fun t ↦ by
      change -(-⁅-(x t : Deriv), -(y t : Deriv)⁆) = ⁅-(x t : Deriv), -(y t : Deriv)⁆
      exact neg_neg _)
    (fun _ _ _ ↦ typeExt fun _ ↦ rfl)

private abbrev polyFst : carrier Poly Deriv ⟶ ordinary.carrier := 𝟙 _
private abbrev polySnd : carrier Poly Deriv ⟶ reversed.carrier :=
  linear (-(LinearMap.id : Deriv →ₗ[Poly] Deriv))

/-- The carrier pullback of identity and negation consists of matching pairs `(d, -d)`. -/
private theorem polyCarrierPullback :
    IsPullback polyFst.hom polySnd.hom polyLeft.linear.hom polyRight.linear.hom := by
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨typeExt fun d ↦ (neg_neg d).symm, ?_, ?_⟩
  · exact fun _ _ h ↦ h.1
  · intro d e h
    change d = -e at h
    exact ⟨d, rfl, (congrArg Neg.neg h).trans (neg_neg e)⟩

private abbrev polyPullback := ofCarrierPullback polyFst polySnd polyCarrierPullback
private abbrev polyProj₁ := pullbackFst polyFst polySnd polyCarrierPullback
private abbrev polyProj₂ := pullbackSnd polyFst polySnd polyCarrierPullback
private abbrev partialX : Deriv := Polynomial.derivative'

example : IsPullback polyProj₁ polyProj₂ polyLeft polyRight :=
  isPullback_ofCarrierPullback polyFst polySnd polyCarrierPullback

example : (polyProj₁.linear.hom partialX, polyProj₂.linear.hom partialX) =
    (partialX, -partialX) := rfl

example : polyPullback.anchor (partialX, Polynomial.X) = (1 : Poly) := by
  change Polynomial.derivative' (R := ℚ) Polynomial.X = 1
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X]

example : ordinary.anchor (polyProj₁.linear.hom partialX, Polynomial.X) = (1 : Poly) := by
  change Polynomial.derivative' (R := ℚ) Polynomial.X = 1
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X]

example : reversed.anchor (polyProj₂.linear.hom partialX, Polynomial.X) = (1 : Poly) := by
  change (-(-partialX)) Polynomial.X = 1
  rw [neg_neg, Polynomial.derivative'_apply, Polynomial.derivative_X]

end Polynomial

#print axioms LieRinehartObjCat.ofCarrierPullback
#print axioms LieRinehartObjCat.isPullback_ofCarrierPullback

end LieRinehartPullbackTest
