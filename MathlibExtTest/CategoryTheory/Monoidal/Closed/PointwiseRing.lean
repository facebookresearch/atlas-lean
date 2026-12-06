/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Closed.PointwiseRing
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.Defs

/-!
Consumer tests for the pointwise ring object of functions `(ihom X).obj R`. The abstract sections
assume only `Closed X` (and `Closed Y` for precomposition); the ring object `R` need not be
commutative, so the order of the pointwise product is pinned by `uncurry (f * g) =
uncurry f * uncurry g`. The concrete section computes in `Type` with `X = Bool` and
`R = ZMod 4`: the function `true ↦ 2, false ↦ 1` squares to `true ↦ 0, false ↦ 1`, evaluation at
`true` and restriction along the point `true` send it to `2`, and the constant function `3` is
sent to `3` by evaluation.

The ring objects `typeRingObj S` and `typeCommRingObj S` of `Type` defined here, a ring `S` with
its operations as morphisms, are reused by other consumer tests.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd toUnit lift)
open scoped AddMonObj MonObj RingObj CommRingObj CategoryTheory.MonoidalClosed.Pointwise

universe v u

noncomputable section

namespace PointwiseRingTest

section Abstract

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (X : C) [Closed X] (R : C) [RingObj R]

example (T : C) : Ring (T ⟶ (ihom X).obj R) := inferInstance

/-- Uncurrying computes the pointwise operations, in the order of the factors. -/
example {T : C} (f g h : T ⟶ (ihom X).obj R) :
    uncurry (f * g + h) = uncurry f * uncurry g + uncurry h := by
  simp

example {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry (f - -g) = uncurry f + uncurry g := by
  rw [uncurry_sub, uncurry_neg, sub_neg_eq_add]

example {T : C} (f g : T ⟶ (ihom X).obj R) : uncurry (g + f) = uncurry g + uncurry f :=
  uncurry_add g f

example : RingObj ((ihom X).obj R) := ringObj X R

example : MonObj ((ihom X).obj R) := monObj X R

/-- The pointwise monoid is Mathlib's transported monoid for the finite-product monoidal
structure on `ihom X`, and so is the pointwise additive group. -/
example :
    letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
    (Functor.monObjObj (F := ihom X) (X := R) : MonObj ((ihom X).obj R)) = monObj X R :=
  rfl

example :
    letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
    (Functor.addGrpObjObj (F := ihom X) (G := R) : AddGrpObj ((ihom X).obj R)) = addGrpObj X R :=
  rfl

example : AddGrpObj ((ihom X).obj R) := addGrpObj X R

example (T : C) : uncurry (1 : T ⟶ (ihom X).obj R) = 1 ∧ uncurry (0 : T ⟶ (ihom X).obj R) = 0 :=
  ⟨uncurry_one T, uncurry_zero T⟩

/-- The ring isomorphism with `X ⊗ T ⟶ R`, in both directions. -/
example {T : C} (F G : X ⊗ T ⟶ R) :
    (uncurryRingEquiv X R T).symm (F * G) = curry F * curry G := by
  rw [map_mul, uncurryRingEquiv_symm_apply, uncurryRingEquiv_symm_apply]

example {T : C} (f : T ⟶ (ihom X).obj R) : uncurryRingEquiv X R T f = uncurry f :=
  rfl

/-- Constant functions: `uncurry (r ≫ const X R) = snd X T ≫ r`, a ring morphism. -/
example {T : C} (r : T ⟶ R) : uncurry (r ≫ const X R) = snd X T ≫ r :=
  uncurry_comp_const r

example {T : C} (r s : T ⟶ R) :
    (r * s) ≫ const X R = (r ≫ const X R) * (s ≫ const X R) :=
  MonObj.mul_comp r s _

example {T : C} (r s : T ⟶ R) :
    (r + s) ≫ const X R = (r ≫ const X R) + (s ≫ const X R) :=
  AddMonObj.add_comp r s _

/-- Precomposition along `h : Y ⟶ X` restricts functions and is a ring morphism. -/
example {Y : C} [Closed Y] (h : Y ⟶ X) {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry ((f * g) ≫ (pre h).app R) = (h ▷ T ≫ uncurry f) * (h ▷ T ≫ uncurry g) := by
  rw [MonObj.mul_comp, uncurry_mul, uncurry_pre_app, uncurry_pre_app]

/-- Postcomposition with a ring morphism `φ` is a ring morphism. -/
example {S : C} [RingObj S] (φ : R ⟶ S) [IsRingHom φ] {T : C} (f g : T ⟶ (ihom X).obj R) :
    uncurry ((f * g) ≫ (ihom X).map φ) = (uncurry f ≫ φ) * (uncurry g ≫ φ) := by
  rw [MonObj.mul_comp, uncurry_mul, uncurry_natural_right, uncurry_natural_right]

/-- Evaluation at a global element is a ring morphism, computed by `comp_evalAt`. -/
example (p : 𝟙_ C ⟶ X) {T : C} (f g : T ⟶ (ihom X).obj R) :
    (f * g) ≫ evalAt p R =
      (lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry f) * (lift (toUnit T ≫ p) (𝟙 T) ≫ uncurry g) := by
  rw [MonObj.mul_comp, comp_evalAt, comp_evalAt]

/-- Evaluation is natural in the values: `(ihom X).map g ≫ evalAt p Z = evalAt p Y ≫ g`. -/
example {Y Z : C} (p : 𝟙_ C ⟶ X) (g : Y ⟶ Z) :
    (ihom X).map g ≫ evalAt p Z = evalAt p Y ≫ g :=
  map_comp_evalAt p g

example (p : 𝟙_ C ⟶ X) {T : C} (r : T ⟶ R) : (r ≫ const X R) ≫ evalAt p R = r := by
  rw [comp_evalAt, uncurry_comp_const, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- `IsRingHom.ofPointLaws` recognizes the composite of constants and evaluation as a ring
morphism from its action on generalized elements; preservation of zero is derived. -/
example (p : 𝟙_ C ⟶ X) : IsRingHom (const X R ≫ evalAt p R) :=
  IsRingHom.ofPointLaws _ (fun _ ↦ by rw [MonObj.one_comp])
    (fun a b ↦ by rw [MonObj.mul_comp]) (fun a b ↦ by rw [AddMonObj.add_comp])

example (p : 𝟙_ C ⟶ X) {T : C} : (0 : T ⟶ R) ≫ const X R ≫ evalAt p R = 0 := by
  have := IsRingHom.ofPointLaws (const X R ≫ evalAt p R) (fun _ ↦ by rw [MonObj.one_comp])
    (fun a b ↦ by rw [MonObj.mul_comp]) (fun a b ↦ by rw [AddMonObj.add_comp])
  exact AddMonObj.zero_comp _

end Abstract

section Commutative

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (X : C) [Closed X] (R : C) [CommRingObj R]

example (T : C) : CommRing (T ⟶ (ihom X).obj R) := inferInstance

example : CommRingObj ((ihom X).obj R) := commRingObj X R

example : IsCommMonObj ((ihom X).obj R) ∧ IsCommAddMonObj ((ihom X).obj R) :=
  ⟨isCommMonObj X R, isCommAddMonObj X R⟩

example {T : C} (f g : T ⟶ (ihom X).obj R) : f * g = g * f :=
  mul_comm f g

end Commutative

section Types

/-- A ring `S` as a ring object of `Type u`: its operations as morphisms. -/
@[instance_reducible]
def typeRingObj (S : Type u) [Ring S] : RingObj (C := Type u) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

/-- A commutative ring `S` as a commutative ring object of `Type u`. -/
@[instance_reducible]
def typeCommRingObj (S : Type u) [CommRing S] : CommRingObj (C := Type u) S :=
  { typeRingObj S with mul_comm := by ext p; exact _root_.mul_comm p.2 p.1 }

attribute [local instance] typeCommRingObj

/-- The function `true ↦ 2, false ↦ 1` on `Bool`, a global element of
`(ihom Bool).obj (ZMod 4)`. -/
def f₀ : 𝟙_ Type ⟶ (ihom Bool).obj (ZMod 4) :=
  curry (↾fun p : Bool × PUnit ↦ if p.1 then (2 : ZMod 4) else 1)

theorem uncurry_f₀_mul_f₀ (b : Bool) :
    uncurry (f₀ * f₀) (b, PUnit.unit) = if b then 0 else 1 := by
  rw [uncurry_mul, f₀, uncurry_curry]
  cases b <;> decide

/-- Evaluation at `true` sends `f₀ * f₀` to `2 * 2 = 0` and `f₀` to `2`. -/
example : (f₀ * f₀) ≫ evalAt (↾fun _ ↦ true) (ZMod 4) = 0 := by
  rw [comp_evalAt]
  ext u
  exact uncurry_f₀_mul_f₀ true

example : (f₀ ≫ evalAt (↾fun _ ↦ true) (ZMod 4)) PUnit.unit = 2 := by
  rw [comp_evalAt, f₀, uncurry_curry]
  rfl

/-- Restriction along the point `true : PUnit ⟶ Bool` sends `f₀` to the constant `2` on `PUnit`. -/
example : uncurry (f₀ ≫ (pre (↾fun _ ↦ true : PUnit ⟶ Bool)).app (ZMod 4)) (PUnit.unit,
    PUnit.unit) = 2 := by
  rw [uncurry_pre_app, f₀, uncurry_curry]
  rfl

/-- The constant function `3` has value `3` at `false`. -/
example : uncurry ((↾fun _ ↦ (3 : ZMod 4) : 𝟙_ Type ⟶ ZMod 4) ≫ const Bool (ZMod 4))
    (false, PUnit.unit) = 3 := by
  rw [uncurry_comp_const]
  rfl

end Types

end PointwiseRingTest
