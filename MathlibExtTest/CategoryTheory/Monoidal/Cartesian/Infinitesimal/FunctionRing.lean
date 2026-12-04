/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FunctionRing
public import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
Consumer tests for the pointwise ring object of functions `(ihom X).obj R`. The abstract sections
assume only `Closed X` (and `Closed Y` for precomposition); the ring object `R` need not be
commutative, so the order of the pointwise product is pinned by `uncurry (f * g) =
uncurry f * uncurry g`. The concrete section computes in `Type` with `X = Bool` and
`R = ZMod 4`: the function `true ↦ 2, false ↦ 1` squares to `true ↦ 0, false ↦ 1`, evaluation at
`true` and restriction along the point `true` send it to `2`, and the constant function `3` is
sent to `3` by evaluation.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd toUnit lift)
open scoped AddMonObj MonObj RingObj CommRingObj CategoryTheory.MonoidalClosed.Pointwise

universe v u

noncomputable section

namespace FunctionRingTest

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
structure on `ihom X`. -/
example :
    letI : (ihom X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts (ihom X)
    (Functor.monObjObj (F := ihom X) (X := R) : MonObj ((ihom X).obj R)) = monObj X R :=
  monObjObj_eq_monObj X R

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

example (p : 𝟙_ C ⟶ X) {T : C} (r : T ⟶ R) : (r ≫ const X R) ≫ evalAt p R = r := by
  rw [comp_evalAt, uncurry_comp_const, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- `IsRingHom.of_comp` recognizes the composite of constants and evaluation as a ring
morphism from its action on generalized elements. -/
example (p : 𝟙_ C ⟶ X) : IsRingHom (const X R ≫ evalAt p R) :=
  IsRingHom.of_comp _ (fun _ ↦ by rw [MonObj.one_comp]) (fun _ ↦ by rw [AddMonObj.zero_comp])
    (fun a b ↦ by rw [MonObj.mul_comp]) (fun a b ↦ by rw [AddMonObj.add_comp])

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

attribute [local instance] SquareZeroTest.typeCommRingObj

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

end FunctionRingTest
