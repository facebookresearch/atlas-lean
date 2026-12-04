/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalCurrying
public import MathlibExt.CategoryTheory.Monoidal.Closed.GlobalElements
public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomInterchange
public import MathlibExt.CategoryTheory.Monoidal.Closed.LimitComparison
public import MathlibExt.CategoryTheory.Monoidal.Closed.Endomorphisms
public import MathlibExt.CategoryTheory.Monoidal.Closed.GroupObjects
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Algebra.Group.End

/-!
Consumer tests for currying, global elements, interchange, limit comparisons and
internal endomorphism monoids. The general sections assume only the displayed
closed objects. The `Type` sections use nonconstant maps and noncommuting
permutations so that order and inverse direction are visible.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MonObj
open scoped MonObj

universe v u

namespace ClosedMappingObjectsTest

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

example (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)] (X : C) :
    (ihomCurryNatIso A B).hom.app X ≫ (ihomCurryNatIso A B).inv.app X = 𝟙 _ := by
  simp

example (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)] {X Y : C} (f : X ⟶ Y) :
    (ihom (A ⊗ B)).map f ≫ (ihomCurryNatIso A B).hom.app Y =
      (ihomCurryNatIso A B).hom.app X ≫ (ihom B).map ((ihom A).map f) :=
  (ihomCurryNatIso A B).hom.naturality f

example {A B X : C} [Closed A] [Closed B] (a : A ⟶ B) (f : B ⟶ X) :
    uncurry' (curry' f ≫ (pre a).app X) = a ≫ f := by
  rw [uncurry'_pre, uncurry'_curry']

example {A X Y : C} [Closed A] (f : X ⟶ Y) (g : A ⟶ X) :
    uncurry' (curry' g ≫ (ihom A).map f) = g ≫ f := by
  rw [uncurry'_map, uncurry'_curry']

example {P A X : C} [Closed A] (e : P ≅ 𝟙_ C) (f : A ⟶ X) :
    (pointedHomEquiv A X e).symm (pointedHomEquiv A X e f) = f :=
  Equiv.symm_apply_apply _ _

example {P A : C} [Closed A] (e : P ≅ 𝟙_ C) :
    (pointedHomEquiv A A e).symm (e.hom ≫ MonoidalClosed.id A) = 𝟙 A := by
  rw [← pointedHomEquiv_id, Equiv.symm_apply_apply]

example {P : C} [Closed P] [Closed (𝟙_ C)] (e : P ≅ 𝟙_ C) (X : C) :
    (pointedIhomIso e).hom.app X ≫ (pointedIhomIso e).inv.app X = 𝟙 _ := by
  simp

example (A B : C) [Closed A] [Closed B] [Closed (A ⊗ B)] {X Y : C} (f : X ⟶ Y) :
    (ihom (A ⊗ B)).map f ≫ ihomCurry A B Y =
      ihomCurry A B X ≫ (ihom B).map ((ihom A).map f) := ihomCurry_naturality A B f

example {A B X : C} [Closed A] [Closed B] (a : A ⟶ B) (f : B ⟶ X) :
    curry' (a ≫ f) = curry' f ≫ (pre a).app X := curry'_pre a f

example {P : C} [Closed P] [Closed (𝟙_ C)] (e : P ≅ 𝟙_ C) (X : C) :
    uncurry ((pointedIhomIso e).inv.app X) = e.hom ▷ X ≫ (λ_ X).hom :=
  pointedIhomIso_inv_uncurry e X

end General

section CartesianCoordinates

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

noncomputable local instance (A : C) [Closed A] : (ihom A).Monoidal := ihomMonoidal A

example {P : C} [Closed P] [Closed (𝟙_ C)] (e : P ≅ 𝟙_ C) (X : C) :
    (pointedIhomIso e).inv.app X = curry (CartesianMonoidalCategory.snd P X) :=
  pointedIhomIso_inv_eq_curry_snd e X

example {A W X Y : C} [Closed A] (f : W ⟶ (ihom A).obj X) (g : W ⟶ (ihom A).obj Y) :
    uncurry (CartesianMonoidalCategory.lift f g ≫ Functor.LaxMonoidal.μ (ihom A) X Y) =
      CartesianMonoidalCategory.lift (uncurry f) (uncurry g) := uncurry_lift_ihom_μ f g

example {A X Y Z : C} [Closed X] [Closed Y]
    (f : A ⟶ (ihom X).obj Y) (g : A ⟶ (ihom Y).obj Z) :
    uncurry (CartesianMonoidalCategory.lift f g ≫ comp X Y Z) =
      CartesianMonoidalCategory.lift (uncurry f) (CartesianMonoidalCategory.snd X A) ≫
        uncurry g := uncurry_lift_comp f g

example (A : C) [Closed A] (G : Grp C) (f g : A ⟶ G.X) :
    curryHomMulEquiv A G (f * g) = curryHomMulEquiv A G f * curryHomMulEquiv A G g :=
  curry'_mul A G f g

example (A : C) [Closed A] (G : Grp C) :
    ((ihomGrp A).obj G).X = (ihom A).obj G.X := rfl

example (A : C) [Closed A] (G : Grp C) : curryHomMulEquiv A G 1 = 1 := curry'_one A G

example (A : C) [Closed A] (G : Grp C) (f : A ⟶ G.X) :
    curryHomMulEquiv A G f⁻¹ = (curryHomMulEquiv A G f)⁻¹ := curry'_inv A G f

end CartesianCoordinates

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

example (A B : C) [Closed A] [Closed B] (X : C) :
    (ihomInterchange A B).inv.app X ≫ (ihomInterchange A B).hom.app X = 𝟙 _ := by
  simp

example (A B : C) [Closed A] [Closed B] {X Y : C} (f : X ⟶ Y) :
    (ihom B).map ((ihom A).map f) ≫ (ihomInterchange A B).hom.app Y =
      (ihomInterchange A B).hom.app X ≫ (ihom A).map ((ihom B).map f) :=
  (ihomInterchange A B).hom.naturality f

example (A B : C) [Closed A] [Closed B] {P X : C}
    (p : P ⟶ (ihom A).obj ((ihom B).obj X)) :
    uncurry (uncurry (p ≫ (ihomInterchange A B).inv.app X)) =
      (α_ A B P).inv ≫ (β_ A B).hom ▷ P ≫ (α_ B A P).hom ≫ uncurry (uncurry p) :=
  ihomInterchange_inv_uncurry A B p

example (A D X : C) [Closed A] [Closed D] {P : C} (z : P ⟶ D)
    (b : P ⟶ (ihom A).obj X) (γ : {γ : D ⟶ (ihom A).obj X // z ≫ γ = b}) :
    (basedInterchangeEquiv A D X z b).symm (basedInterchangeEquiv A D X z b γ) = γ :=
  Equiv.symm_apply_apply _ _

example (A : C) [Closed A] {B B' : C} [Closed B] [Closed B'] (f : B ⟶ B') (X : C) :
    (pre f).app ((ihom A).obj X) ≫ (ihomInterchange A B).hom.app X =
      (ihomInterchange A B').hom.app X ≫ (ihom A).map ((pre f).app X) :=
  ihomInterchange_hom_pre A f X

example (A : C) {B B' : C} (f : B ⟶ B') (P : C) :
    f ▷ (A ⊗ P) ≫ (tensorInterchange A B').hom.app P =
      (tensorInterchange A B).hom.app P ≫ A ◁ (f ▷ P) :=
  tensorInterchange_natural_right A f P

example (A B : C) [Closed A] [Closed B] {X : C}
    (p : 𝟙_ C ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry (uncurry' (p ≫ (ihomInterchange A B).hom.app X)) =
      (β_ A B).inv ≫ uncurry (uncurry' p) := uncurry_uncurry'_ihomInterchange A B p

example (A B : C) [Closed A] [Closed B] {X : C}
    (p : 𝟙_ C ⟶ (ihom B).obj ((ihom A).obj X)) :
    uncurry' (p ≫ (ihomInterchange A B).hom.app X) =
      curry ((β_ A B).inv ≫ uncurry (uncurry' p)) := uncurry'_ihomInterchange A B p

example {A P X : C} [Closed A] [Closed P] [Closed (𝟙_ C)] (e : P ≅ 𝟙_ C)
    (f : A ⟶ X) :
    uncurry (f ≫ (pointedIhomIso e).inv.app X) =
      (β_ A P).inv ≫ uncurry (pointedHomEquiv A X e f) := pointedBase_uncurry e f

example (A D X : C) [Closed A] [Closed D] {P : C} [Closed P] [Closed (𝟙_ C)]
    (z : P ⟶ D) (e : P ≅ 𝟙_ C) (f : A ⟶ X)
    (γ : {γ : D ⟶ (ihom A).obj X // z ≫ γ = pointedHomEquiv A X e f}) :
    (basedPointedInterchangeEquiv A D X z e f).symm
      (basedPointedInterchangeEquiv A D X z e f γ) = γ := Equiv.symm_apply_apply _ _

end Braided

section LimitsAndEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

example {J : Type} [Category J] (D : C) [Closed D] (F : J ⥤ C) [HasLimit F]
    [HasLimit (F ⋙ ihom D)] (j : J) :
    (preservesLimitIso (ihom D) F).inv ≫ (ihom D).map (limit.π F j) =
      limit.π (F ⋙ ihom D) j :=
  preservesLimitIso_inv_π _ _ _

example {J : Type} [Category J] {D E : C} [Closed D] [Closed E] (d : D ⟶ E)
    (F : J ⥤ C) [HasLimit F] [HasLimit (F ⋙ ihom D)] [HasLimit (F ⋙ ihom E)] (j : J) :
    (pre d).app (limit F) ≫ (preservesLimitIso (ihom D) F).hom ≫ limit.π _ j =
      (preservesLimitIso (ihom E) F).hom ≫ limit.π _ j ≫ (pre d).app (F.obj j) := by
  rw [pre_app_comp_preservesLimitIso_hom_assoc, limMap_π]
  rfl

example (X : C) [Closed X] :
    η[(endMon X).X] = MonoidalClosed.id X := endMon_one X

example (X : C) [Closed X] :
    μ[(endMon X).X] = MonoidalClosed.comp X X X := endMon_mul X

end LimitsAndEnd

section Types

/-- The transposition of `0` and `1` in `Fin 3`. -/
private def swap01 : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The transposition of `1` and `2` in `Fin 3`; it does not commute with `swap01`. -/
private def swap12 : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The point of `[Fin 3, Fin 3]` in `Type` attached to a function. -/
private def pt (f : Fin 3 → Fin 3) : 𝟙_ (Type) ⟶ (ihom (Fin 3 : Type)).obj (Fin 3) :=
  curry' (↾f : (Fin 3 : Type) ⟶ Fin 3)

private theorem uncurry'_pt (f : Fin 3 → Fin 3) (x : Fin 3) :
    uncurry' (pt f) x = f x := by
  rw [pt, uncurry'_curry']
  rfl

/-- The same points, as elements of the internal endomorphism monoid. -/
private abbrev ept (f : Fin 3 → Fin 3) : 𝟙_ (Type) ⟶ (endMon (Fin 3 : Type)).X := pt f

private theorem uncurry'_mul (p q : 𝟙_ (Type) ⟶ (endMon (Fin 3 : Type)).X) (x : Fin 3) :
    uncurry' (p * q) x = uncurry' q (uncurry' p x) := rfl

/-- Internal composition applies the first factor first: `swap01` then `swap12`
sends `0` to `2`, the reverse order sends `0` to `1`. -/
example : uncurry' (ept swap01 * ept swap12) 0 = 2 := by
  rw [uncurry'_mul, uncurry'_pt, uncurry'_pt]
  rfl

example : uncurry' (ept swap12 * ept swap01) 0 = 1 := by
  rw [uncurry'_mul, uncurry'_pt, uncurry'_pt]
  rfl

example : ept swap01 * ept swap12 ≠ ept swap12 * ept swap01 := by
  intro h
  have h₀ := congrArg (fun p : 𝟙_ (Type) ⟶ (endMon (Fin 3 : Type)).X ↦ uncurry' p 0) h
  simp only [uncurry'_mul, uncurry'_pt] at h₀
  exact absurd h₀ (by decide)

/-- The exponent map `swap12`, as a morphism of `Type`. -/
private def tw : (Fin 3 : Type) ⟶ Fin 3 := ↾swap12

/-- Restricting the point of `swap01` along the nonidentity exponent map `tw`
gives the composite `swap01 ∘ swap12`. -/
example : uncurry' (pt swap01 ≫ (pre tw).app _) 1 = 2 := by
  rw [uncurry'_pre]
  change swap01 (swap12 1) = 2
  rfl

/-- In `Type`, double uncurrying after interchange evaluates the original family
with its two arguments exchanged. -/
example (p : 𝟙_ (Type) ⟶ (ihom (Bool : Type)).obj ((ihom (Fin 3 : Type)).obj ℕ))
    (a : Fin 3) (b : Bool) :
    uncurry (uncurry (p ≫ (ihomInterchange (Fin 3 : Type) (Bool : Type)).hom.app ℕ))
        (b, (a, PUnit.unit)) =
      uncurry (uncurry p) (a, (b, PUnit.unit)) := by
  rw [ihomInterchange_hom_uncurry]
  rfl

/-- A genuinely nonconstant family to test interchange in both directions. -/
private def nested : PUnit ⟶ (ihom (Bool : Type)).obj ((ihom (Fin 3 : Type)).obj ℕ) :=
  ↾fun _ ↦ ↾fun b ↦ ↾fun a ↦ if b then 100 + a.val else a.val

example : uncurry (uncurry (nested ≫ (ihomInterchange (Fin 3 : Type) (Bool : Type)).hom.app ℕ))
    (true, ((2 : Fin 3), PUnit.unit)) = 102 := by
  rw [ihomInterchange_hom_uncurry]
  rfl

/-- Input to the inverse is supplied independently rather than by applying
an abstract isomorphism round-trip identity. -/
private def reverseNested : PUnit ⟶ (ihom (Fin 3 : Type)).obj ((ihom (Bool : Type)).obj ℕ) :=
  ↾fun _ ↦ ↾fun a ↦ ↾fun b ↦ if b then 200 + a.val else a.val

example : uncurry (uncurry
    (reverseNested ≫ (ihomInterchange (Fin 3 : Type) (Bool : Type)).inv.app ℕ))
    ((1 : Fin 3), (true, PUnit.unit)) = 201 := by
  rw [ihomInterchange_inv_uncurry]
  rfl

/-- A based family with a nontrivial value away from its distinguished false point. -/
private def basedFamily :
    {γ : Bool ⟶ (ihom (Fin 3 : Type)).obj ℕ //
      (↾fun _ : PUnit ↦ false) ≫ γ = ↾fun _ ↦ ↾fun a : Fin 3 ↦ a.val} :=
  ⟨↾fun b ↦ ↾fun a : Fin 3 ↦ if b then 10 + a.val else a.val, rfl⟩

example : uncurry ((basedInterchangeEquiv (Fin 3 : Type) (Bool : Type) ℕ
    (↾fun _ : PUnit ↦ false) (↾fun _ ↦ ↾fun a : Fin 3 ↦ a.val) basedFamily).val)
    (true, (2 : Fin 3)) = 12 := rfl

private def basedVector :
    {V : Fin 3 ⟶ (ihom (Bool : Type)).obj ℕ //
      (↾fun _ : PUnit ↦ false) ▷ (Fin 3 : Type) ≫ uncurry V =
        (β_ (Fin 3 : Type) (PUnit : Type)).inv ≫
          uncurry (↾fun _ : PUnit ↦ ↾fun a : Fin 3 ↦ a.val)} :=
  ⟨↾fun a : Fin 3 ↦ ↾fun b ↦ if b then 30 + a.val else a.val, rfl⟩

example : uncurry ((basedInterchangeEquiv (Fin 3 : Type) (Bool : Type) ℕ
    (↾fun _ : PUnit ↦ false) (↾fun _ ↦ ↾fun a : Fin 3 ↦ a.val)).symm basedVector).val
    ((1 : Fin 3), true) = 31 := rfl

example : uncurry ((basedPointedInterchangeEquiv (Fin 3 : Type) (Bool : Type) ℕ
    (↾fun _ : PUnit ↦ false) (Iso.refl (PUnit : Type)) (↾fun a : Fin 3 ↦ a.val))
    ⟨basedFamily.val, rfl⟩).val (true, (2 : Fin 3)) = 12 := rfl

example : uncurry ((basedPointedInterchangeEquiv (Fin 3 : Type) (Bool : Type) ℕ
    (↾fun _ : PUnit ↦ false) (Iso.refl (PUnit : Type)) (↾fun a : Fin 3 ↦ a.val)).symm
    ⟨basedVector.val, by ext a; rfl⟩).val ((2 : Fin 3), true) = 32 := rfl

private def addFamily : Bool ⟶ (ihom (ℕ : Type)).obj ℕ :=
  ↾fun b ↦ ↾fun n ↦ n + (if b then 1 else 3)

private def multiplyFamily : Bool ⟶ (ihom (ℕ : Type)).obj ℕ :=
  ↾fun b ↦ ↾fun n ↦ n * (if b then 2 else 4)

example : uncurry (CartesianMonoidalCategory.lift addFamily multiplyFamily ≫
    comp (ℕ : Type) ℕ ℕ) (5, true) = 12 := by
  rw [uncurry_lift_comp]
  rfl

example : uncurry (CartesianMonoidalCategory.lift multiplyFamily addFamily ≫
    comp (ℕ : Type) ℕ ℕ) (5, true) = 11 := by
  rw [uncurry_lift_comp]
  rfl

end Types

end ClosedMappingObjectsTest
