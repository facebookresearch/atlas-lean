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

end General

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

end Types

end ClosedMappingObjectsTest
