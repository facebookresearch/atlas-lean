/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartMorphism
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Polynomial.Derivation

/-! Tests for fixed-scalar internal Lie–Rinehart morphisms. -/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.LieRinehartObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace LieRinehartMorphismTest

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

private def typeRingMap {S A : Type} [CommRing S] [CommRing A] (f : S →+* A) : S ⟶ A := ↾f

private instance {S A : Type} [CommRing S] [CommRing A] (f : S →+* A) :
    IsRingHom (typeRingMap f) where
  zero_hom := typeExt fun _ ↦ map_zero f
  add_hom := typeExt fun p ↦ map_add f p.1 p.2
  one_hom := typeExt fun _ ↦ map_one f
  mul_hom := typeExt fun p ↦ map_mul f p.1 p.2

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

private def typeLinear {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (f : V →ₗ[A] W) :
    typeCarrier A V ⟶ typeCarrier A W :=
  ModuleObjCat.Hom.ofPointLaws (↾f)
    (fun x y ↦ typeExt fun t ↦ f.map_add (x t) (y t))
    (fun a x ↦ typeExt fun t ↦ f.map_smul (a t) (x t))

section Abelian

private abbrev idZ := typeRingMap (RingHom.id ℤ)

local instance : ModuleObj (C := Type) ℤ (ℤ × ℤ) := typeModule ℤ (ℤ × ℤ)

private abbrev abelian : LieRinehartObjCat idZ :=
  ofEquations (typeCarrier ℤ (ℤ × ℤ)) 0 0
    ((isLieRinehartRing_iff_lieRinehartEquations _ _ _).1
      (IsLieRinehartAlgebra.zero idZ (ℤ × ℤ)).toIsLieRinehartRing)
    (AddMonObj.comp_zero _)

private def abelianHom (f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) : abelian ⟶ abelian :=
  Hom.ofPointLaws (typeLinear f)
    (fun _ x y ↦ by
      exact typeExt fun _ ↦ f.map_zero)
    (fun _ x a ↦ typeExt fun _ ↦ rfl)

private abbrev firstProjection : abelian ⟶ abelian :=
  abelianHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ))

private abbrev secondProjection : abelian ⟶ abelian :=
  abelianHom ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

/-- The two coordinate projections are nonidentity morphisms and commute: both composites are
zero. The equality is detected by the faithful carrier functor. -/
example : firstProjection ≠ 𝟙 abelian ∧ secondProjection ≠ 𝟙 abelian ∧
    firstProjection ≫ secondProjection = secondProjection ≫ firstProjection := by
  refine ⟨?_, ?_, (LieRinehartObjCat.forget idZ).map_injective (typeExt fun _ ↦ rfl)⟩
  · intro h
    have bad := congrArg (fun f : abelian ⟶ abelian ↦ f.linear.hom (0, 1)) h
    change ((0, 0) : ℤ × ℤ) = (0, 1) at bad
    exact zero_ne_one (congrArg Prod.snd bad)
  · intro h
    have bad := congrArg (fun f : abelian ⟶ abelian ↦ f.linear.hom (1, 0)) h
    change ((0, 0) : ℤ × ℤ) = (1, 0) at bad
    exact zero_ne_one (congrArg Prod.fst bad)

end Abelian

section Polynomial

open Polynomial

private abbrev Poly := ℚ[X]
private abbrev Deriv := Derivation ℚ Poly Poly
private abbrev base := typeRingMap (algebraMap ℚ Poly)

local instance : ModuleObj (C := Type) Poly Deriv := typeModule Poly Deriv

/-- Put the derivation bracket and evaluation anchor on the carrier in coordinates `e`. -/
private abbrev inCoordinates (e : Deriv ≃ₗ[Poly] Deriv) : LieRinehartObjCat base where
  carrier := typeCarrier Poly Deriv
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
      anchor_algebraMap := fun x r ↦ typeExt fun t ↦
        (e (x t)).map_algebraMap (r t) }

private abbrev ordinary := inCoordinates (LinearEquiv.refl Poly Deriv)
private abbrev reversed := inCoordinates (LinearEquiv.neg Poly (M := Deriv))

/-- Negation from the sign-reversed derivations to ordinary derivations preserves both squares. -/
private def negate : reversed ⟶ ordinary :=
  Hom.ofPointLaws (typeLinear (-(LinearMap.id : Deriv →ₗ[Poly] Deriv)))
    (fun _ x y ↦ typeExt fun t ↦ by
      change -(-⁅-(x t : Deriv), -(y t : Deriv)⁆) = ⁅-(x t : Deriv), -(y t : Deriv)⁆
      exact neg_neg _)
    (fun _ _ _ ↦ typeExt fun _ ↦ rfl)

private def constant {V : Type} (x : V) : PUnit ⟶ V := ↾fun _ ↦ x

private def nativeLinear (f : typeCarrier Poly Deriv ⟶ typeCarrier Poly Deriv) :
    Deriv →ₗ[Poly] Deriv where
  toFun x := f.hom x
  map_add' x y := congrArg (fun g : PUnit ⟶ Deriv ↦ g PUnit.unit)
    ((f.linearMap PUnit).map_add (constant x) (constant y))
  map_smul' a x := congrArg (fun g : PUnit ⟶ Deriv ↦ g PUnit.unit)
    ((f.linearMap PUnit).map_smul (constant a) (constant x))

/-- Read an internal morphism of polynomial derivations in ordinary derivation coordinates. -/
private def readback {e₁ e₂ : Deriv ≃ₗ[Poly] Deriv}
    (f : inCoordinates e₁ ⟶ inCoordinates e₂) :
    LieRinehartAlgebra.Hom (AlgHom.id ℚ Poly) Deriv Deriv := by
  let map := e₂.toLinearMap.comp ((nativeLinear f.linear).comp e₁.symm.toLinearMap)
  refine
    { toFun := map
      map_add' := map.map_add
      map_smul' := ?_
      map_lie' := ?_
      map_smul_apply' := map.map_smul
      apply_lie' := ?_ }
  · intro r x
    simpa only [IsScalarTower.algebraMap_smul, RingHom.id_apply] using
      map.map_smul (algebraMap ℚ Poly r) x
  · intro x y
    have h := congrArg (fun g : PUnit ⟶ Deriv ↦ g PUnit.unit)
      (Hom.map_bracket_apply f (constant (e₁.symm x)) (constant (e₁.symm y)))
    change f.linear.hom (e₁.symm ⁅e₁ (e₁.symm x), e₁ (e₁.symm y)⁆) =
      e₂.symm ⁅e₂ (f.linear.hom (e₁.symm x)), e₂ (f.linear.hom (e₁.symm y))⁆ at h
    change e₂ (f.linear.hom (e₁.symm ⁅x, y⁆)) =
      ⁅e₂ (f.linear.hom (e₁.symm x)), e₂ (f.linear.hom (e₁.symm y))⁆
    simpa only [e₁.apply_symm_apply, e₂.apply_symm_apply] using congrArg e₂ h
  · intro a x
    have h := congrArg (fun g : PUnit ⟶ Poly ↦ g PUnit.unit)
      (Hom.map_anchor_apply f (constant (e₁.symm x)) (constant a))
    change e₁ (e₁.symm x) a = e₂ (f.linear.hom (e₁.symm x)) a at h
    change x a = e₂ (f.linear.hom (e₁.symm x)) a
    simpa only [e₁.apply_symm_apply] using h

private def dx : PUnit ⟶ Deriv := constant Polynomial.derivative'
private def xPolynomial : PUnit ⟶ Poly := constant Polynomial.X

/-- On the internal carrier, the sign-change map sends `d/dX` to `-d/dX`, of value `-1` at `X`. -/
example : ((dx ≫ negate.linear.hom) PUnit.unit : Deriv) Polynomial.X = (-1 : Poly) := by
  change -(Polynomial.derivative' (R := ℚ) Polynomial.X) = -1
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X]

/-- In ordinary derivation coordinates, the same map preserves the value of `d/dX` at `X`. -/
example : (readback negate) Polynomial.derivative' Polynomial.X = (1 : Poly) := by
  have h := LieRinehartAlgebra.Hom.apply_lie (readback negate) Polynomial.X Polynomial.derivative'
  change Polynomial.derivative (Polynomial.X : Poly) =
    (readback negate) Polynomial.derivative' Polynomial.X at h
  rw [Polynomial.derivative_X] at h
  exact h.symm

/-- The zero map preserves the bracket but not the anchor on the ordinary derivations: its
failure on `(d/dX, X)` rules out the carrier anchor square. -/
example : let f := typeLinear (0 : Deriv →ₗ[Poly] Deriv)
    (∀ (T : Type) (x y : T ⟶ ordinary.carrier.X),
      lift x y ≫ ordinary.bracket ≫ f.hom = lift (x ≫ f.hom) (y ≫ f.hom) ≫ ordinary.bracket) ∧
    ordinary.anchor ≠ (f.hom ⊗ₘ 𝟙 (Poly : Type)) ≫ ordinary.anchor := by
  dsimp only
  constructor
  · intro T x y
    apply typeExt
    intro t
    change (0 : Deriv) = ⁅(0 : Deriv), (0 : Deriv)⁆
    simp
  · intro h
    have point := lift dx xPolynomial ≫= h
    simp only [lift_map_assoc, Category.comp_id] at point
    have bad := congrArg (fun g : PUnit ⟶ Poly ↦ g PUnit.unit) point
    change Polynomial.derivative' (R := ℚ) Polynomial.X = 0 at bad
    rw [Polynomial.derivative'_apply, Polynomial.derivative_X] at bad
    exact one_ne_zero bad

end Polynomial

end LieRinehartMorphismTest
