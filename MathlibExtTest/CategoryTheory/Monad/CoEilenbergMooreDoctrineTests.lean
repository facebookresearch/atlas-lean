/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.CoEilenbergMooreDoctrine
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.Defs

/-!
# Coalgebra semantics of comonads in `Cat`

Tests evaluate Mathlib's comonads in `Cat` against their comonad structure on `X.hom`, recover
ordinary comparisons and compatible transformations, and transport a parity coalgebra of the
environment comonad `Bool × -` along a nonidentity flip and along its composite with itself.
Noncommuting carrier transformations discriminate the order of modification composition, the
cofree comparison is checked in both directions, and an adjunction of identity functors with
opposite shifts distinguishes the unit and counit of a lifted bicategorical adjunction.
-/

open CategoryTheory

noncomputable section

universe v u

namespace CoEilenbergMooreDoctrineTests.Evaluation

open Bicategory.OplaxTrans (ComonadBicat)
open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans
open Comonad Comonad.CoEMDoctrine

-- The evaluated counit and comultiplication are Mathlib's comonad structure on `X.hom`.
example (X : ComonadBicat Cat.{v, u}) :
    X.comonad.ε = (Bicategory.Comonad.counit (t := X.hom)).toNatTrans :=
  ComonadBicat.comonad_ε X

example (X : ComonadBicat Cat.{v, u}) :
    X.comonad.δ = (Bicategory.Comonad.comul (t := X.hom)).toNatTrans :=
  ComonadBicat.comonad_δ X

example (C : Type u) [Category.{v} C] (G : Comonad C) :
    (ComonadBicat.ofComonad C G).comonad = G :=
  ComonadBicat.ofComonad_comonad C G

-- Oplax transformations and modifications recover ordinary comparison data.
example {C D : Type u} [Category.{v} C] [Category.{v} D] {G : Comonad C} {H : Comonad D}
    {F : C ⥤ D} (M : CoEMBaseChange G H F) (A : C) :
    (OneCell.baseChange (OneCell.ofBaseChange M)).comparison.app A = M.comparison.app A := rfl

example {C D : Type u} [Category.{v} C] [Category.{v} D] {G : Comonad C} {H : Comonad D}
    {F Q : C ⥤ D} {M : CoEMBaseChange G H F} {N : CoEMBaseChange G H Q}
    (α : CoEMBaseChange.TwoCell M N) (A : C) :
    (TwoCell.baseChange (TwoCell.ofBaseChange α)).carrier.app A = α.carrier.app A := rfl

-- Semantic constraints have identity carrier components in both directions.
example (X : ComonadBicat Cat.{v, u}) (A : X.comonad.Coalgebra) :
    Comonad.Coalgebra.Hom.f ((semantics.mapId X).inv.toNatTrans.app A) = 𝟙 A.A := rfl

example (X : ComonadBicat Cat.{v, u}) (A : X.comonad.Coalgebra) :
    Comonad.Coalgebra.Hom.f ((semantics.mapId X).hom.toNatTrans.app A) = 𝟙 A.A := rfl

example {X Y Z : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) (N : Y ⟶ Z) (A : X.comonad.Coalgebra) :
    Comonad.Coalgebra.Hom.f ((semantics.mapComp M N).hom.toNatTrans.app A) = 𝟙 _ := rfl

-- Semantic action on coalgebras and on modifications.
example {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) (A : X.comonad.Coalgebra) :
    Comonad.Coalgebra.a ((semantics.map M).toFunctor.obj A) =
      (OneCell.carrier M).map A.a ≫ (OneCell.baseChange M).comparison.app A.A := rfl

example {X Y : ComonadBicat Cat.{v, u}} {M N : X ⟶ Y} (α : M ⟶ N) (A : X.comonad.Coalgebra) :
    Comonad.Coalgebra.Hom.f ((semantics.map₂ α).toNatTrans.app A) =
      (TwoCell.carrier α).app A.A := rfl

-- The inverse cofree component is the categorical inverse of the evaluated comparison.
example {X Y : ComonadBicat Cat.{v, u}} (M : X ⟶ Y) [IsIso (OneCell.baseChange M).comparison]
    (A : X.obj) :
    Comonad.Coalgebra.Hom.f ((OneCell.cofreeIso M).inv.app A) =
      (inv (OneCell.baseChange M).comparison).app A := rfl

-- The lifted adjunction's unit and counit are the evaluated semantic unit and counit.
example {X Y : ComonadBicat Cat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : X.comonad.Coalgebra) :
    ((liftAdjunction A).unit.app B).f =
      (((semantics.mapId X).inv ≫ semantics.map₂ A.unit ≫
        (semantics.mapComp f g).hom).toNatTrans.app B).f := rfl

example {X Y : ComonadBicat Cat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : Y.comonad.Coalgebra) :
    ((liftAdjunction A).counit.app B).f =
      (((semantics.mapComp g f).inv ≫ semantics.map₂ A.counit ≫
        (semantics.mapId Y).hom).toNatTrans.app B).f := rfl

example {X Y : ComonadBicat Cat.{v, u}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : X.comonad.Coalgebra) :
    ((liftAdjunction A).unit.app B).f = (TwoCell.carrier A.unit).app B.A := by
  change 𝟙 _ ≫ (TwoCell.carrier A.unit).app B.A ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

-- Any pseudofunctor of comonads in `Cat` has coalgebra semantics.
example {B : Type} [Bicategory.{0, 0} B] (D : Pseudofunctor B (ComonadBicat Cat.{v, u})) (b : B) :
    ((coalgebraSemantics D).obj b : Type _) = (D.obj b).comonad.Coalgebra := rfl

end CoEilenbergMooreDoctrineTests.Evaluation

namespace CoEilenbergMooreDoctrineTests.Environment

open Bicategory.OplaxTrans (ComonadBicat)
open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans
open Comonad Comonad.CoEMDoctrine

private def envFunctor : Type ⥤ Type where
  obj X := Bool × X
  map f := ↾fun p => (p.1, f p.2)

private def env : Comonad Type where
  toFunctor := envFunctor
  ε := { app X := ↾fun p => p.2, naturality _ _ f := by ext x; rfl }
  δ := { app X := ↾fun p => (p.1, p), naturality _ _ f := by ext x; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

private abbrev envObject : ComonadBicat Cat.{0, 1} := ComonadBicat.ofComonad Type env

-- These identity functors only change the stated category, so that concrete coalgebras of `env`
-- can be evaluated as functions of types.
private def toEnv : envObject.comonad.Coalgebra ⥤ env.Coalgebra := 𝟭 _

private def fromEnv : env.Coalgebra ⥤ envObject.comonad.Coalgebra := 𝟭 _

private def parity : env.Coalgebra where
  A := ℕ
  a := ↾fun n => (n % 2 == 0, n)
  counit := by ext n; rfl
  coassoc := by ext n; rfl

private def flipChange : CoEMBaseChange env env (𝟭 Type) where
  comparison := { app X := ↾fun p => (!p.1, p.2)
                  naturality _ _ f := by ext p; rfl }
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

private def flip : envObject ⟶ envObject := OneCell.ofBaseChange flipChange

-- The transported coaction changes parity although the carrier functor is the identity.
example : (toEnv.obj ((OneCell.lift flip).obj (fromEnv.obj parity))).a (3 : ℕ) =
    (true, (3 : ℕ)) := rfl

example : (toEnv.obj ((semantics.map flip).toFunctor.obj (fromEnv.obj parity))).a (4 : ℕ) =
    (false, (4 : ℕ)) := rfl

-- Two flips compose to the original environment, and the compositor is the identity.
example : (toEnv.obj ((OneCell.lift (flip ≫ flip)).obj (fromEnv.obj parity))).a (3 : ℕ) =
    (false, (3 : ℕ)) := rfl

example :
    (toEnv.obj ((OneCell.lift flip ⋙ OneCell.lift flip).obj (fromEnv.obj parity))).a (3 : ℕ) =
      (false, (3 : ℕ)) := rfl

example : (toEnv.map ((OneCell.liftCompIso flip flip).hom.app (fromEnv.obj parity))).f
    (3 : ℕ) = (3 : ℕ) := rfl

example : (toEnv.map ((OneCell.liftCompIso flip flip).inv.app (fromEnv.obj parity))).f
    (3 : ℕ) = (3 : ℕ) := rfl

example : (toEnv.map ((OneCell.liftIdIso envObject).hom.app (fromEnv.obj parity))).f
    (5 : ℕ) = (5 : ℕ) := rfl

private def flipIso : env.toFunctor ⋙ (𝟭 Type) ≅ (𝟭 Type) ⋙ env.toFunctor :=
  NatIso.ofComponents
    (fun X => { hom := ↾fun p => (!p.1, p.2)
                inv := ↾fun p => (!p.1, p.2)
                hom_inv_id := by
                  ext p
                  change (!!p.1, p.2) = p
                  cases p with | mk b x => cases b <;> rfl
                inv_hom_id := by
                  ext p
                  change (!!p.1, p.2) = p
                  cases p with | mk b x => cases b <;> rfl })
    (by intro X Y f; ext p; rfl)

private instance : IsIso (OneCell.baseChange flip).comparison := by
  change IsIso flipIso.hom
  infer_instance

-- Both components of the cofree comparison along the flip are discriminated.
example : (toEnv.map ((OneCell.cofreeIso flip).hom.app ℕ)).f (true, (3 : ℕ)) =
    (false, (3 : ℕ)) := rfl

private abbrev cofreeTransport := envObject.comonad.cofree ⋙ OneCell.lift flip

example : (toEnv.map ((OneCell.cofreeIso flip).inv.app ℕ)).f (false, (3 : ℕ)) =
    (true, (3 : ℕ)) :=
  congrArg (fun φ : cofreeTransport.obj ℕ ⟶ cofreeTransport.obj ℕ =>
      (toEnv.map φ).f (true, (3 : ℕ)))
    ((OneCell.cofreeIso flip).hom_inv_id_app ℕ)

end CoEilenbergMooreDoctrineTests.Environment

namespace CoEilenbergMooreDoctrineTests.Modifications

open Bicategory.OplaxTrans (ComonadBicat)
open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans
open Comonad Comonad.CoEMDoctrine

private abbrev idObject : ComonadBicat Cat.{0, 1} := ComonadBicat.ofComonad Type (Comonad.id Type)

private def toId : idObject.comonad.Coalgebra ⥤ (Comonad.id Type).Coalgebra := 𝟭 _

private def boolCoalgebra : idObject.comonad.Coalgebra where
  A := Bool
  a := 𝟙 _

private def constBool : Type ⥤ Type := (Functor.const Type).obj Bool

private def flipConst : constBool ⟶ constBool where
  app _ := ↾Bool.not
  naturality := by intros; ext b; rfl

private def forceTrue : constBool ⟶ constBool where
  app _ := ↾(fun _ => true)
  naturality := by intros; ext b; rfl

private def changeConst : CoEMBaseChange (Comonad.id Type) (Comonad.id Type) constBool where
  comparison := { app := fun _ => 𝟙 Bool }
  counit_app := by intro X; rfl
  comultiplication_app := by intro X; rfl

private def cell (α : constBool ⟶ constBool) :
    OneCell.ofBaseChange changeConst ⟶ OneCell.ofBaseChange changeConst :=
  TwoCell.ofBaseChange
    { carrier := α
      compatibility_app := fun _ => (Category.id_comp _).trans (Category.comp_id _).symm }

-- Noncommuting modifications discriminate the order of vertical composition.
example : (toId.map ((semantics.map₂ (cell flipConst ≫ cell forceTrue)).toNatTrans.app
    boolCoalgebra)).f false = true := by
  rw [semantics.map₂_comp]
  rfl

example : (toId.map ((semantics.map₂ (cell forceTrue ≫ cell flipConst)).toNatTrans.app
    boolCoalgebra)).f false = false := by
  rw [semantics.map₂_comp]
  rfl

example (b : Bool) :
    (toId.map ((semantics.map₂ (𝟙 (OneCell.ofBaseChange changeConst))).toNatTrans.app
      boolCoalgebra)).f b = b := by
  rw [semantics.map₂_id]
  rfl

end CoEilenbergMooreDoctrineTests.Modifications

-- Multiplication by `ofAdd 1` is a non-involutive automorphism of the identity functor, so the
-- unit and counit of the following adjunction are distinguished.
namespace CoEilenbergMooreDoctrineTests.Shift

open Bicategory.OplaxTrans (ComonadBicat)
open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans Oplax.OplaxTrans.OplaxFunctor
open Comonad Comonad.CoEMDoctrine

private abbrev C := SingleObj (Multiplicative ℤ)

private def shiftAdjunction : (𝟭 C) ⊣ (𝟭 C) where
  unit :=
    { app _ := Multiplicative.ofAdd 1
      naturality _ _ f := mul_comm (G := Multiplicative ℤ) _ _ }
  counit :=
    { app _ := Multiplicative.ofAdd (-1)
      naturality _ _ f := mul_comm (G := Multiplicative ℤ) _ _ }
  left_triangle_components _ := by rfl
  right_triangle_components _ := by rfl

private abbrev comonadObject : ComonadBicat Cat.{0, 0} :=
  ComonadBicat.ofComonad C (Comonad.id C)

private def coalgebra : comonadObject.comonad.Coalgebra where
  A := SingleObj.star (Multiplicative ℤ)
  a := 𝟙 (SingleObj.star (Multiplicative ℤ))
  counit := rfl
  coassoc := rfl

private def comonadAdjunction : Bicategory.Adjunction (𝟙 comonadObject) (𝟙 comonadObject) where
  unit.as :=
    { app _ := shiftAdjunction.unit.toCatHom₂
      naturality _ := by apply Cat.Hom₂.ext; ext X; rfl }
  counit.as :=
    { app _ := shiftAdjunction.counit.toCatHom₂
      naturality _ := by apply Cat.Hom₂.ext; ext X; rfl }
  left_triangle := by
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    apply Cat.Hom₂.ext
    ext X
    rfl
  right_triangle := by
    apply Oplax.OplaxTrans.homCategory.ext
    intro a
    apply Cat.Hom₂.ext
    ext X
    rfl

example : ((liftAdjunction comonadAdjunction).unit.app coalgebra).f =
    Multiplicative.ofAdd (1 : ℤ) := rfl

example : ((liftAdjunction comonadAdjunction).counit.app coalgebra).f =
    Multiplicative.ofAdd (-1 : ℤ) := rfl

end CoEilenbergMooreDoctrineTests.Shift
