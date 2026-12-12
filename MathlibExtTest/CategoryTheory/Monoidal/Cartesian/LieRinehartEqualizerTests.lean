/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartEqualizer
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
For `A = ℚ[X]`, a pair `(D,u)` acts on `A` by the first-order operator `D + u·(-)`.
Its Lie–Rinehart bracket is the commutator; its anchor forgets the multiplication term.
The equalizer of identity and the map dropping that term consists of the derivations.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.LieRinehartObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

noncomputable section

namespace LieRinehartEqualizerTest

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

open Polynomial

private abbrev Poly := ℚ[X]
private abbrev Deriv := Derivation ℚ Poly Poly
private abbrev Operator := Deriv × Poly

private def constants : (ℚ : Type) ⟶ Poly := ↾(algebraMap ℚ Poly)

private instance : IsRingHom constants where
  zero_hom := typeExt fun _ ↦ map_zero (algebraMap ℚ Poly)
  add_hom := typeExt fun p ↦ map_add (algebraMap ℚ Poly) p.1 p.2
  one_hom := typeExt fun _ ↦ map_one (algebraMap ℚ Poly)
  mul_hom := typeExt fun p ↦ map_mul (algebraMap ℚ Poly) p.1 p.2

private abbrev typeCarrier (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] :
    ModuleObjCat (C := Type) A where
  X := V
  moduleObj := typeModule A V

private abbrev carrier (V : Type) [AddCommGroup V] [Module Poly V] := typeCarrier Poly V

private def linear {A V W : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] (f : V →ₗ[A] W) : typeCarrier A V ⟶ typeCarrier A W :=
  ModuleObjCat.Hom.ofPointLaws (↾f) (fun x y ↦ typeExt fun t ↦ f.map_add (x t) (y t))
    (fun a x ↦ typeExt fun t ↦ f.map_smul (a t) (x t))

private def br (x y : Operator) : Operator := (⁅x.1, y.1⁆, x.1 y.2 - y.1 x.2)

private theorem br_add_left (x y z : Operator) : br (x + y) z = br x z + br y z := by
  apply Prod.ext (LieRing.add_lie x.1 y.1 z.1)
  change (x.1 + y.1) z.2 - z.1 (x.2 + y.2) = (x.1 z.2 - z.1 x.2) + (y.1 z.2 - z.1 y.2)
  simp only [add_apply, map_add]
  abel

private theorem br_add_right (x y z : Operator) : br x (y + z) = br x y + br x z := by
  apply Prod.ext (LieRing.lie_add x.1 y.1 z.1)
  change x.1 (y.2 + z.2) - (y.1 + z.1) x.2 = (x.1 y.2 - y.1 x.2) + (x.1 z.2 - z.1 x.2)
  simp only [add_apply, map_add]
  abel

private theorem br_self (x : Operator) : br x x = 0 :=
  Prod.ext (LieRing.lie_self x.1) (sub_self _)

private theorem br_jacobi (x y z : Operator) : br x (br y z) = br (br x y) z + br y (br x z) := by
  apply Prod.ext (LieRing.leibniz_lie x.1 y.1 z.1)
  change x.1 (y.1 z.2 - z.1 y.2) - ⁅y.1, z.1⁆ x.2 =
    (⁅x.1, y.1⁆ z.2 - z.1 (x.1 y.2 - y.1 x.2)) +
      (y.1 (x.1 z.2 - z.1 x.2) - ⁅x.1, z.1⁆ y.2)
  simp only [Derivation.commutator_apply, map_sub]
  abel

private theorem br_smul (x y : Operator) (a : Poly) :
    br x (a • y) = a • br x y + x.1 a • y := by
  apply Prod.ext
  · exact LieRinehartRing.leibniz_smul_right x.1 y.1 a
  · change x.1 (a * y.2) - (a • y.1) x.2 = a * (x.1 y.2 - y.1 x.2) + x.1 a * y.2
    rw [Derivation.leibniz, smul_apply]
    simp only [smul_eq_mul]
    ring

local instance : ModuleObj (C := Type) Poly Operator := typeModule Poly Operator

private abbrev operators : LieRinehartObjCat constants where
  carrier := carrier Operator
  bracket := ↾fun p ↦ br p.1 p.2
  anchor := ↾fun p ↦ p.1.1 p.2
  laws :=
    { add_lie := fun x y z ↦ typeExt fun t ↦ br_add_left (x t) (y t) (z t)
      lie_add := fun x y z ↦ typeExt fun t ↦ br_add_right (x t) (y t) (z t)
      lie_self := fun x ↦ typeExt fun t ↦ br_self (x t)
      leibniz_lie := fun x y z ↦ typeExt fun t ↦ br_jacobi (x t) (y t) (z t)
      anchor_add_left := fun x y a ↦ typeExt fun t ↦ add_apply (x t).1 (y t).1 (a t)
      anchor_add_right := fun x a b ↦ typeExt fun t ↦ map_add (x t).1 (a t) (b t)
      anchor_leibniz_lie := fun x y a ↦ typeExt fun t ↦ by
        change (x t).1 ((y t).1 (a t)) = ⁅(x t).1, (y t).1⁆ (a t) + (y t).1 ((x t).1 (a t))
        rw [Derivation.commutator_apply, sub_add_cancel]
      anchor_smul_left := fun a b x ↦ typeExt fun t ↦ smul_apply (x t).1 (a t) (b t)
      anchor_mul := fun x a b ↦ typeExt fun t ↦ by
        change (x t).1 (a t * b t) = a t * (x t).1 (b t) + (x t).1 (a t) * b t
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (b t)]
      lie_smul := fun x y a ↦ typeExt fun t ↦ br_smul (x t) (y t) (a t)
      anchor_algebraMap := fun x r ↦ typeExt fun t ↦ (x t).1.map_algebraMap (r t) }

private def dropTerm : operators ⟶ operators :=
  Hom.ofPointLaws (linear (LinearMap.prod (LinearMap.fst Poly Deriv Poly) 0))
    (fun _ x y ↦ typeExt fun t ↦ by
      change ((br (x t) (y t)).1, 0) = br ((x t).1, 0) ((y t).1, 0)
      refine Prod.ext rfl ?_
      change (0 : Poly) = (x t).1 0 - (y t).1 0
      simp)
    (fun _ _ _ ↦ typeExt fun _ ↦ rfl)

private abbrev j : carrier Deriv ⟶ operators.carrier := linear (LinearMap.inl Poly Deriv Poly)

private theorem carrierCondition :
    j.hom ≫ (𝟙 operators : operators ⟶ operators).linear.hom = j.hom ≫ dropTerm.linear.hom :=
  typeExt fun _ ↦ rfl

private def carrierLimit : IsLimit (Fork.ofι j.hom carrierCondition) := by
  apply Types.typeEqualizerOfUnique
  intro x hx
  have hx₂ : x.2 = 0 := congrArg (Prod.snd : Operator → Poly) hx
  refine ⟨x.1, Prod.ext rfl hx₂.symm, ?_⟩
  intro d hd
  exact congrArg (Prod.fst : Operator → Deriv) hd

private abbrev derivations := ofCarrierEqualizer j carrierCondition carrierLimit
private abbrev inclusion := equalizerι j carrierCondition carrierLimit
private abbrev derivationsFork := carrierEqualizerFork j carrierCondition carrierLimit
private def derivationsLimit : IsLimit derivationsFork :=
  isLimit_carrierEqualizerFork j carrierCondition carrierLimit

private abbrev dx : Deriv := Polynomial.derivative'
private abbrev matching : Bool ⟶ operators.carrier.X := ↾fun b ↦ (if b then dx else 0, 0)
private abbrev nonmatching : Bool ⟶ operators.carrier.X :=
  ↾fun b ↦ (if b then dx else 0, if b then 1 else 0)

example : matching ≫ (𝟙 operators : operators ⟶ operators).linear.hom =
    matching ≫ dropTerm.linear.hom := typeExt fun _ ↦ rfl

example : ∃ s : Bool ⟶ derivations.carrier.X, s ≫ inclusion.linear.hom = matching :=
  ⟨↾fun b ↦ if b then dx else (0 : Deriv), typeExt fun _ ↦ rfl⟩

example : ¬ ∃ s : Bool ⟶ derivations.carrier.X, s ≫ inclusion.linear.hom = nonmatching := by
  rintro ⟨s, hs⟩
  have h := ConcreteCategory.congr_hom hs true
  exact zero_ne_one (congrArg (Prod.snd : Operator → Poly) h)

private theorem dropCondition : dropTerm ≫ 𝟙 operators = dropTerm ≫ dropTerm :=
  hom_ext (typeExt fun _ ↦ rfl)

private def actualLift : operators ⟶ derivations :=
  Fork.IsLimit.lift derivationsLimit dropTerm dropCondition

example : actualLift.linear.hom (dx, Polynomial.X) = dx := by
  have hf : actualLift ≫ inclusion = dropTerm := Fork.IsLimit.lift_ι' derivationsLimit _ _
  have h := congrArg (fun f : operators ⟶ operators ↦ f.linear.hom (dx, Polynomial.X)) hf
  exact congrArg (Prod.fst : Operator → Deriv) h

example : derivations.anchor (dx, Polynomial.X) = (1 : Poly) := by
  change Polynomial.derivative' (R := ℚ) Polynomial.X = 1
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X]

example : operators.anchor (inclusion.linear.hom dx, Polynomial.X) = (1 : Poly) := by
  change Polynomial.derivative' (R := ℚ) Polynomial.X = 1
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X]

private abbrev bracketValue : Deriv := derivations.bracket (dx, (Polynomial.X : Poly) • dx)

example : bracketValue Polynomial.X = (1 : Poly) := by
  let x : Unit ⟶ Deriv := ↾fun _ ↦ dx
  let y : Unit ⟶ Deriv := ↾fun _ ↦ (Polynomial.X : Poly) • dx
  have h := ConcreteCategory.congr_hom
    (equalizerBracket_apply_ι j carrierCondition carrierLimit x y) ()
  have hv := congrArg (fun u : Operator ↦ u.1 Polynomial.X) h
  change bracketValue Polynomial.X = ⁅dx, (Polynomial.X : Poly) • dx⁆ Polynomial.X at hv
  rw [hv, Derivation.commutator_apply, smul_apply, smul_apply]
  have hx : dx Polynomial.X = (1 : Poly) := by
    rw [Polynomial.derivative'_apply, Polynomial.derivative_X]
  rw [hx, smul_eq_mul, Derivation.map_one_eq_zero, mul_one]
  simp [hx]

#print axioms LieRinehartObjCat.ofCarrierEqualizer
#print axioms LieRinehartObjCat.isLimit_carrierEqualizerFork

end LieRinehartEqualizerTest
