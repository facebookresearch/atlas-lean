/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.EilenbergMooreCopresentation
import MathlibExt.CategoryTheory.Monad.EilenbergMooreDoctrine
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.Defs

/-!
# Coalgebra transport and monad bicategory consumers

Tests cover independent carrier universes, noncommuting transformations, parity coalgebras
for the environment comonad, both directions of strong base-change squares, and the unit
and counit components of lifted adjunctions. A shift by a non-involutive automorphism of the
identity functor on `SingleObj (Multiplicative ℤ)` distinguishes forward and inverse
square components. A tagged carrier tests explicit split-equalizer creation through a
non-identity forgetful isomorphism, including the transported cone legs.
-/

open CategoryTheory

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CoEilenbergMooreTests.Generic

open CategoryTheory.Comonad

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

-- Identity comonads permit genuinely arbitrary carrier functors and transformations.
private def identityChange (F : C ⥤ D) :
    StrongCoEMBaseChange (Comonad.id C) (Comonad.id D) F where
  comparison := (Functor.leftUnitor F ≪≫ (Functor.rightUnitor F).symm).hom
  counit_app := by simp [Comonad.id]
  comultiplication_app := by simp [Comonad.id]
  comparison_isIso := (Functor.leftUnitor F ≪≫ (Functor.rightUnitor F).symm).isIso_hom

private def identityCell {F Q : C ⥤ D} (α : F ⟶ Q) :
    CoEMBaseChange.TwoCell (identityChange F).toCoEMBaseChange
      (identityChange Q).toCoEMBaseChange where
  carrier := α
  compatibility_app := by simp [identityChange, Comonad.id]

example (F : C ⥤ D) (A : (Comonad.id C).Coalgebra) :
    ((identityChange F).lift.obj A).A = F.obj A.A := rfl

example (F : C ⥤ D) {A B : (Comonad.id C).Coalgebra} (f : A ⟶ B) :
    ((identityChange F).lift.map f).f = F.map f.f := rfl

example {F Q : C ⥤ D} (α : F ⟶ Q) (A : (Comonad.id C).Coalgebra) :
    ((identityCell α).lift.app A).f = α.app A.A := rfl

example {F Q : C ⥤ D} (α : F ⟶ Q) :
    (identityChange F).lift ⟶ (identityChange Q).lift := (identityCell α).lift

example {F Q : C ⥤ D} {R S : D ⥤ E} (α : F ⟶ Q) (β : R ⟶ S) :
    ((identityCell α).hcomp (identityCell β)).lift =
      ((identityChange F).toCoEMBaseChange.liftCompIso
        (identityChange R).toCoEMBaseChange).hom ≫
      ((identityCell α).lift ◫ (identityCell β).lift) ≫
      ((identityChange Q).toCoEMBaseChange.liftCompIso
        (identityChange S).toCoEMBaseChange).inv :=
  CoEMBaseChange.TwoCell.lift_hcomp _ _

example (G : Comonad C) (A : G.Coalgebra) :
    ((CoEMBaseChange.liftIdIso G).inv.app A).f = 𝟙 A.A := rfl

example {G : Comonad C} {H : Comonad D} {K : Comonad E}
    {F : C ⥤ D} {Q : D ⥤ E} (M : CoEMBaseChange G H F) (N : CoEMBaseChange H K Q)
    (A : G.Coalgebra) : ((M.liftCompIso N).inv.app A).f = 𝟙 (Q.obj (F.obj A.A)) := rfl

example {G : Comonad C} {H : Comonad D} {F Q : C ⥤ D}
    (M : CoEMBaseChange G H F) (N : CoEMBaseChange G H Q) (e : F ≅ Q)
    (h : ∀ X, M.comparison.app X ≫ H.map (e.hom.app X) =
      e.hom.app (G.obj X) ≫ N.comparison.app X) (A : G.Coalgebra) :
    ((CoEMBaseChange.TwoCell.liftIso e h).inv.app A).f = e.inv.app A.A := rfl

example {G : Comonad C} {H : Comonad D} {F : C ⥤ D}
    (M : StrongCoEMBaseChange G H F) (X : C) :
    (M.cofreeIso.hom.app X).f = M.comparison.app X := rfl

example {G : Comonad C} {H : Comonad D} {F : C ⥤ D}
    (M : StrongCoEMBaseChange G H F) (X : C) :
    (M.cofreeIso.inv.app X).f = M.comparisonIso.inv.app X := rfl

example {G : Comonad C} {H : Comonad D} {F : C ⥤ D}
    (M : StrongCoEMBaseChange G H F) (X : C) :
    (M.cofreeIso.hom.app X).f ≫ (M.cofreeIso.inv.app X).f = 𝟙 _ :=
  congrArg Coalgebra.Hom.f (M.cofreeIso.hom_inv_id_app X)

-- Supplied carrier adjunctions lift without invertibility of the unit or counit.
example {F : C ⥤ D} {Q : D ⥤ C} (adj : F ⊣ Q) :
    (identityChange F).lift ⊣ (identityChange Q).lift :=
  CoEMBaseChange.liftAdjunction (identityChange F).toCoEMBaseChange
    (identityChange Q).toCoEMBaseChange adj
    (by simp [identityChange, CoEMBaseChange.id, CoEMBaseChange.comp, Comonad.id])
    (by simp [identityChange, CoEMBaseChange.id, CoEMBaseChange.comp, Comonad.id])

-- Both components agree with the supplied carrier adjunction, for arbitrary comparisons.
example {G : Comonad C} {H : Comonad D} {F : C ⥤ D} {Q : D ⥤ C}
    (M : CoEMBaseChange G H F) (N : CoEMBaseChange H G Q) (adj : F ⊣ Q)
    (hu : ∀ X, (CoEMBaseChange.id G).comparison.app X ≫ G.map (adj.unit.app X) =
      adj.unit.app (G.obj X) ≫ (M.comp N).comparison.app X)
    (hc : ∀ X, (N.comp M).comparison.app X ≫ H.map (adj.counit.app X) =
      adj.counit.app (H.obj X) ≫ (CoEMBaseChange.id H).comparison.app X)
    (A : G.Coalgebra) (B : H.Coalgebra) :
    ((M.liftAdjunction N adj hu hc).unit.app A).f = adj.unit.app A.A ∧
      ((M.liftAdjunction N adj hu hc).counit.app B).f = adj.counit.app B.A := by
  constructor
  · change 𝟙 _ ≫ adj.unit.app A.A ≫ 𝟙 _ = adj.unit.app A.A
    rw [Category.id_comp, Category.comp_id]
  · change 𝟙 _ ≫ adj.counit.app B.A ≫ 𝟙 _ = adj.counit.app B.A
    rw [Category.id_comp, Category.comp_id]

end CoEilenbergMooreTests.Generic

namespace CoEilenbergMooreTests.Behavior

open CategoryTheory.Comonad

private def boolCoalgebra : (Comonad.id (Type)).Coalgebra where
  A := Bool
  a := 𝟙 _

-- The identity transport comparison fixes both Boolean inputs.
example (b : Bool) :
    ((CoEMBaseChange.liftIdIso (Comonad.id Type)).inv.app boolCoalgebra).f b = b := rfl

private def constBool : Type ⥤ Type := Functor.const Type |>.obj Bool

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

private def cell (α : constBool ⟶ constBool) : CoEMBaseChange.TwoCell changeConst changeConst where
  carrier := α
  compatibility_app := by
    intro X
    exact (Category.id_comp _).trans (Category.comp_id _).symm

-- Noncommuting transformations discriminate the order of vertical composition.
example : (((cell flipConst).comp (cell forceTrue)).lift.app boolCoalgebra).f false = true := by
  rw [CoEMBaseChange.TwoCell.lift_comp]
  rfl

example : (((cell forceTrue).comp (cell flipConst)).lift.app boolCoalgebra).f false = false := by
  rw [CoEMBaseChange.TwoCell.lift_comp]
  rfl

example (b : Bool) : ((CoEMBaseChange.TwoCell.id changeConst).lift.app boolCoalgebra).f b = b := by
  rw [CoEMBaseChange.TwoCell.lift_id]
  rfl

end CoEilenbergMooreTests.Behavior

namespace CoEilenbergMooreTests.Copresentation

open CategoryTheory.EilenbergMooreCopresentation

variable {C : Type u₁} [Category.{v₁} C]

private def literal (G : Comonad C) : EilenbergMooreCopresentation G.forget where
  comonad := G
  equivalence := CategoryTheory.Equivalence.refl
  forgetIso := Functor.leftUnitor _

example (G : Comonad C) : G.forget.Faithful := (literal G).faithful

example (G : Comonad C) : G.forget.ReflectsIsomorphisms := (literal G).reflectsIsomorphisms

example (G : Comonad C) : G.forget.IsLeftAdjoint := (literal G).isLeftAdjoint

example (G : Comonad C) : G.forget ⊣ (literal G).cofree := (literal G).adjunction

example (G : Comonad C) {A B : G.Coalgebra} (f g : A ⟶ B)
    [G.forget.IsCosplitPair f g] : CreatesLimit (Limits.parallelPair f g) G.forget :=
  (literal G).createsCosplitEqualizer f g

example (G : Comonad C) : ComonadicLeftAdjoint G.forget :=
  (literal G).comonadicLeftAdjoint

example (G : Comonad C) : EilenbergMooreCopresentation G.forget :=
  letI := (literal G).createsCosplitEqualizers
  ofCreatesCosplitEqualizers G.adj

example (G : Comonad C) : EilenbergMooreCopresentation G.forget :=
  ofComonadicLeftAdjoint G.forget

example (G : Comonad C) :
    StrongBaseChange (literal G) (literal G) (𝟭 C) (𝟭 G.Coalgebra) :=
  StrongBaseChange.id _

example (G : Comonad C) :
    (𝟭 G.Coalgebra) ⋙ G.forget ≅ G.forget ⋙ (𝟭 C) :=
  (StrongBaseChange.id (literal G)).carrierIso

example (G : Comonad C) :
    (literal G).cofree ⋙ (𝟭 G.Coalgebra) ≅ (𝟭 C) ⋙ (literal G).cofree :=
  (StrongBaseChange.id (literal G)).cofreeIso

example (G : Comonad C) :
    (literal G).equivalence.inverse ⋙ (𝟭 G.Coalgebra) ≅
      (StrongBaseChange.id (literal G)).comonadComparison.lift ⋙
        (literal G).equivalence.inverse :=
  (StrongBaseChange.id (literal G)).inverseLiftIso

example (G : Comonad C) :
    StrongBaseChange (literal G) (literal G) ((𝟭 C) ⋙ (𝟭 C))
      ((𝟭 G.Coalgebra) ⋙ (𝟭 G.Coalgebra)) :=
  (StrongBaseChange.id (literal G)).comp (StrongBaseChange.id (literal G))

end CoEilenbergMooreTests.Copresentation

namespace CoEilenbergMooreTests.MonadSemantics

open CategoryTheory.Monad CategoryTheory.Monad.EMDoctrine
open Bicategory.LaxTrans (MonadBicat)

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans Lax.LaxTrans.LaxFunctor

-- Lax transformations recover ordinary comparison data.
example (C D : Type u₁) [Category.{v₁} C] [Category.{v₁} D]
    (T : Monad C) (S : Monad D) (F : C ⥤ D) (M : EMBaseChange T S F) (A : C) :
    (OneCell.baseChange (OneCell.ofBaseChange M)).comparison.app A = M.comparison.app A := rfl

example (C : Type u₁) [Category.{v₁} C] (T : Monad C) :
    (MonadBicat.ofMonad C T).monad = T := MonadBicat.ofMonad_monad C T

example (C D : Type u₁) [Category.{v₁} C] [Category.{v₁} D]
    (T : Monad C) (S : Monad D) (F : C ⥤ D) (M : EMBaseChange T S F) (A : T.Algebra) :
    ((OneCell.lift (OneCell.ofBaseChange M)).obj A).A = F.obj A.A := rfl

-- Semantic constraints have identity carrier components in both directions.
example (X : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}) (A : X.monad.Algebra) :
    Monad.Algebra.Hom.f ((semantics.mapId X).inv.toNatTrans.app A) = 𝟙 A.A := rfl

example {X Y Z : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}}
    (M : X ⟶ Y) (N : Y ⟶ Z) (A : (MonadBicat.monad X).Algebra) :
    Monad.Algebra.Hom.f ((semantics.mapComp M N).hom.toNatTrans.app A) = 𝟙 _ := rfl

-- Semantic action on objects and on modifications.
example {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}}
    (M : X ⟶ Y) (A : (MonadBicat.monad X).Algebra) :
    Monad.Algebra.a ((semantics.map M).toFunctor.obj A) =
      (OneCell.baseChange M).comparison.app A.A ≫ (OneCell.carrier M).map A.a := rfl

example (C D : Type u₁) [Category.{v₁} C] [Category.{v₁} D] (T : Monad C) (S : Monad D)
    {F Q : C ⥤ D} {M : EMBaseChange T S F} {N : EMBaseChange T S Q}
    (α : EMBaseChange.TwoCell M N) (A : (MonadBicat.monad (MonadBicat.ofMonad C T)).Algebra) :
    Monad.Algebra.Hom.f ((semantics.map₂ (TwoCell.ofBaseChange α)).toNatTrans.app A) =
      α.carrier.app A.A := rfl

-- The inverse free-algebra component is the categorical inverse of the comparison.
example {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}}
    (M : X ⟶ Y) [IsIso (OneCell.baseChange M).comparison]
    (A : X.carrier) :
    Monad.Algebra.Hom.f ((OneCell.freeIso M).inv.app A) =
      (inv (OneCell.baseChange M).comparison).app A := rfl

example {B : Type} [Bicategory.{0, 0} B] (D : IndexedMonadFamily.{0, 0, 0, v₁, u₁} B)
    {b c : B} (f : b ⟶ c) (A : MonadBicat.carrier (D.toPseudofunctor.obj b)) :
    Monad.Algebra.Hom.f ((D.freeBaseChangeIso f).inv.app A) =
      (inv (OneCell.baseChange (D.toPseudofunctor.map f)).comparison).app A := rfl

example {B : Type} [Bicategory.{0, 0} B] (D : IndexedMonadFamily.{0, 0, 0, v₁, u₁} B) (b : B) :
    ((algebraSemantics D.toPseudofunctor).obj b : Type _) =
      (MonadBicat.monad (D.toPseudofunctor.obj b)).Algebra := rfl

-- The lifted adjunction's unit is the evaluated semantic unit.
example {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : (MonadBicat.monad X).Algebra) :
    ((liftAdjunction A).unit.app B).f =
      (((semantics.mapId X).inv ≫ semantics.map₂ A.unit ≫
        (semantics.mapComp f g).hom).toNatTrans.app B).f := rfl

-- Counit evaluation uses the inverse compositor, then the counit, then the unitor.
example {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : (MonadBicat.monad Y).Algebra) :
    ((liftAdjunction A).counit.app B).f =
      (((semantics.mapComp g f).inv ≫ semantics.map₂ A.counit ≫
        (semantics.mapId Y).hom).toNatTrans.app B).f := rfl

-- The lifted unit and counit have the carrier components of the bicategorical unit and counit.
example {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : (MonadBicat.monad X).Algebra) :
    ((liftAdjunction A).unit.app B).f = (TwoCell.carrier A.unit).app B.A := by
  change 𝟙 _ ≫ (TwoCell.carrier A.unit).app B.A ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

example {X Y : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : (MonadBicat.monad Y).Algebra) :
    ((liftAdjunction A).counit.app B).f = (TwoCell.carrier A.counit).app B.A := by
  change 𝟙 _ ≫ (TwoCell.carrier A.counit).app B.A ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

-- The identity bicategorical adjunction lifts to an adjunction on algebra categories.
example (X : Bicategory.LaxTrans.MonadBicat Cat.{v₁, u₁}) :
    OneCell.lift (𝟙 X) ⊣ OneCell.lift (𝟙 X) :=
  liftAdjunction (Bicategory.Adjunction.id X)

end CoEilenbergMooreTests.MonadSemantics

namespace CoEilenbergMooreTests.Environment
open CategoryTheory.Comonad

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

example : (flipChange.lift.obj parity).a (3 : ℕ) = (true, (3 : ℕ)) := rfl

example : (flipChange.lift.obj parity).a (4 : ℕ) = (false, (4 : ℕ)) := rfl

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

private def strongFlip : StrongCoEMBaseChange env env (𝟭 Type) where
  toCoEMBaseChange := flipChange
  comparison_isIso := by
    change IsIso flipIso.hom
    infer_instance

private def presentation : EilenbergMooreCopresentation env.forget where
  comonad := env
  equivalence := CategoryTheory.Equivalence.refl
  forgetIso := Functor.leftUnitor _

private def square : EilenbergMooreCopresentation.StrongBaseChange
    presentation presentation (𝟭 Type) strongFlip.lift where
  comonadComparison := strongFlip
  liftIso := Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

-- The structured transport changes parity even though its carrier is unchanged.
example : (square.comonadComparison.lift.obj parity).a (3 : ℕ) = (true, (3 : ℕ)) := rfl

example : (square.carrierIso.hom.app parity) (3 : ℕ) = (3 : ℕ) := rfl

example : (square.carrierIso.inv.app parity) (3 : ℕ) = (3 : ℕ) := rfl

example : (square.inverseLiftIso.hom.app parity).f (3 : ℕ) = (3 : ℕ) := rfl

example : (square.inverseLiftIso.inv.app parity).f (3 : ℕ) = (3 : ℕ) := rfl

example : (square.cofreeIso.hom.app ℕ).f (true, (3 : ℕ)) = (false, (3 : ℕ)) := rfl

example : (square.cofreeIso.inv.app ℕ).f (false, (3 : ℕ)) = (true, (3 : ℕ)) :=
  congrArg (fun φ => φ.f (true, (3 : ℕ))) (square.cofreeIso.hom_inv_id_app ℕ)

-- Two non-identity changes compose to restore the original environment.
example : ((square.comp square).comonadComparison.lift.obj parity).a (3 : ℕ) =
    (false, (3 : ℕ)) := rfl

example : ((square.comp square).liftIso.hom.app parity).f (3 : ℕ) = (3 : ℕ) := rfl

example : ((square.comp square).liftIso.inv.app parity).f (3 : ℕ) = (3 : ℕ) := rfl

example : ((square.comp square).carrierIso.hom.app parity) (3 : ℕ) = (3 : ℕ) := rfl

example : ((square.comp square).carrierIso.inv.app parity) (3 : ℕ) = (3 : ℕ) := rfl

example : ((square.comp square).cofreeIso.hom.app ℕ).f (true, (3 : ℕ)) =
    (true, (3 : ℕ)) := rfl

example : ((square.comp square).cofreeIso.inv.app ℕ).f (true, (3 : ℕ)) =
    (true, (3 : ℕ)) :=
  congrArg (fun φ => φ.f (true, (3 : ℕ))) ((square.comp square).cofreeIso.hom_inv_id_app ℕ)

example : ((square.comp square).inverseLiftIso.hom.app parity).f (3 : ℕ) = (3 : ℕ) := rfl

example : ((square.comp square).inverseLiftIso.inv.app parity).f (3 : ℕ) = (3 : ℕ) := rfl

end CoEilenbergMooreTests.Environment

-- Multiplication by `ofAdd 1` is a non-involutive automorphism of the identity functor, so
-- forward and inverse square components are distinguished.
namespace CoEilenbergMooreTests.CarrierTwist
open CategoryTheory.Comonad CategoryTheory.EilenbergMooreCopresentation

private abbrev C := SingleObj (Multiplicative ℤ)

private abbrev G := Comonad.id C

private def P : EilenbergMooreCopresentation G.forget where
  comonad := G
  equivalence := CategoryTheory.Equivalence.refl
  forgetIso := Functor.leftUnitor _

private def shift : G.Coalgebra ⥤ G.Coalgebra := 𝟭 _

private def shiftIso : shift ≅ 𝟭 G.Coalgebra :=
  NatIso.ofComponents
    (fun A => Comonad.Coalgebra.isoMk
      { hom := Multiplicative.ofAdd 1
        inv := Multiplicative.ofAdd (-1)
        hom_inv_id := by rfl
        inv_hom_id := by rfl }
      (by exact mul_comm (G := Multiplicative ℤ) _ _))
    (by
      intro A B f
      apply Comonad.Coalgebra.Hom.ext
      exact mul_comm (G := Multiplicative ℤ) _ _)

private def R : StrongBaseChange P P (𝟭 C) shift where
  comonadComparison := StrongCoEMBaseChange.id G
  liftIso := Functor.rightUnitor shift ≪≫ shiftIso ≪≫
    (CoEMBaseChange.liftIdIso G).symm ≪≫ (Functor.leftUnitor _).symm

private def A : G.Coalgebra where
  A := SingleObj.star _
  a := 𝟙 _

example : R.carrierIso.hom.app A = Multiplicative.ofAdd (1 : ℤ) := rfl

example : R.carrierIso.inv.app A = Multiplicative.ofAdd (-1 : ℤ) := rfl

example : (R.inverseLiftIso.hom.app A).f = Multiplicative.ofAdd (1 : ℤ) := rfl

example : (R.inverseLiftIso.inv.app A).f = Multiplicative.ofAdd (-1 : ℤ) := rfl

example : (R.cofreeIso.hom.app (SingleObj.star _)).f =
    Multiplicative.ofAdd (1 : ℤ) := rfl

example : (R.cofreeIso.inv.app (SingleObj.star _)).f =
    Multiplicative.ofAdd (-1 : ℤ) := by
  have h := (G.forget.mapIso (R.cofreeIso.app (SingleObj.star _))).eq_inv_comp
    (f := 𝟙 _) (g := Multiplicative.ofAdd (-1 : ℤ))
  have h' := h.mpr rfl
  exact (h'.trans (Category.comp_id _)).symm

example : (R.comp R).carrierIso.hom.app A = Multiplicative.ofAdd (2 : ℤ) := rfl

example : (R.comp R).carrierIso.inv.app A = Multiplicative.ofAdd (-2 : ℤ) := rfl

example : ((R.comp R).liftIso.hom.app A).f = Multiplicative.ofAdd (2 : ℤ) := rfl

example : ((R.comp R).liftIso.inv.app A).f = Multiplicative.ofAdd (-2 : ℤ) := rfl

example : ((R.comp R).inverseLiftIso.hom.app A).f = Multiplicative.ofAdd (2 : ℤ) := rfl

example : ((R.comp R).inverseLiftIso.inv.app A).f = Multiplicative.ofAdd (-2 : ℤ) := rfl

example : ((R.comp R).cofreeIso.hom.app (SingleObj.star _)).f =
    Multiplicative.ofAdd (2 : ℤ) := rfl

example : ((R.comp R).cofreeIso.inv.app (SingleObj.star _)).f =
    Multiplicative.ofAdd (-2 : ℤ) := by
  have h := (G.forget.mapIso ((R.comp R).cofreeIso.app (SingleObj.star _))).eq_inv_comp
    (f := 𝟙 _) (g := Multiplicative.ofAdd (-2 : ℤ))
  exact ((h.mpr rfl).trans (Category.comp_id _)).symm

-- An adjunction of identity functors can have non-identity unit and counit. These opposite
-- shifts distinguish the two components of both lifted adjunctions.
private def shiftAdjunction : (𝟭 C) ⊣ (𝟭 C) where
  unit :=
    { app _ := Multiplicative.ofAdd 1
      naturality _ _ f := mul_comm (G := Multiplicative ℤ) _ _ }
  counit :=
    { app _ := Multiplicative.ofAdd (-1)
      naturality _ _ f := mul_comm (G := Multiplicative ℤ) _ _ }
  left_triangle_components _ := by rfl
  right_triangle_components _ := by rfl

private def coalgebraAdjunction : (CoEMBaseChange.id G).lift ⊣ (CoEMBaseChange.id G).lift :=
  CoEMBaseChange.liftAdjunction (CoEMBaseChange.id G) (CoEMBaseChange.id G) shiftAdjunction
    (by intro X; simp [CoEMBaseChange.id, CoEMBaseChange.comp, G, Comonad.id])
    (by intro X; simp [CoEMBaseChange.id, CoEMBaseChange.comp, G, Comonad.id])

example : (coalgebraAdjunction.unit.app A).f = Multiplicative.ofAdd (1 : ℤ) := rfl

example : (coalgebraAdjunction.counit.app A).f = Multiplicative.ofAdd (-1 : ℤ) := rfl

open CategoryTheory.Monad.EMDoctrine
open Bicategory.LaxTrans (MonadBicat)
open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans Lax.LaxTrans.LaxFunctor

private def monadObject : Bicategory.LaxTrans.MonadBicat Cat.{0, 0} :=
  MonadBicat.ofMonad C (Monad.id C)

private def algebra : (MonadBicat.monad monadObject).Algebra where
  A := SingleObj.star (Multiplicative ℤ)
  a := 𝟙 (SingleObj.star (Multiplicative ℤ))
  unit := rfl
  assoc := rfl

private def monadAdjunction : Bicategory.Adjunction (𝟙 monadObject) (𝟙 monadObject) where
  unit.as :=
    { app _ := shiftAdjunction.unit.toCatHom₂
      naturality _ := by apply Cat.Hom₂.ext; ext X; rfl }
  counit.as :=
    { app _ := shiftAdjunction.counit.toCatHom₂
      naturality _ := by apply Cat.Hom₂.ext; ext X; rfl }
  left_triangle := by
    apply Lax.LaxTrans.homCategory.ext
    intro a
    apply Cat.Hom₂.ext
    ext X
    rfl
  right_triangle := by
    apply Lax.LaxTrans.homCategory.ext
    intro a
    apply Cat.Hom₂.ext
    ext X
    rfl

example : ((liftAdjunction monadAdjunction).unit.app algebra).f =
    Multiplicative.ofAdd (1 : ℤ) := rfl

example : ((liftAdjunction monadAdjunction).counit.app algebra).f =
    Multiplicative.ofAdd (-1 : ℤ) := rfl

end CoEilenbergMooreTests.CarrierTwist

namespace CoEilenbergMooreTests.CosplitCreation

open CategoryTheory.Comonad Limits

private abbrev G := Comonad.id Type

private def boolCoalgebra : G.Coalgebra where
  A := Bool
  a := 𝟙 _

-- This carrier is not definitionally the forgetful functor: its objects carry a unit tag.
private def taggedCarrier : G.Coalgebra ⥤ Type where
  obj A := PUnit × A.A
  map f := ↾fun p => (p.1, f.f p.2)

private def taggedPresentation : EilenbergMooreCopresentation taggedCarrier where
  comonad := G
  equivalence := CategoryTheory.Equivalence.refl
  forgetIso := NatIso.ofComponents
    (fun A =>
      { hom := ↾fun x => (PUnit.unit, x)
        inv := ↾fun p => p.2
        hom_inv_id := by ext x; rfl
        inv_hom_id := by
          ext p
          rcases p with ⟨⟨⟩, x⟩
          rfl })
    (by intro A B f; ext x; rfl)

example : taggedPresentation.forgetIso.hom.app boolCoalgebra true =
    (PUnit.unit, true) := rfl

example : taggedPresentation.forgetIso.inv.app boolCoalgebra (PUnit.unit, true) = true := rfl

private def resetFalse : boolCoalgebra ⟶ boolCoalgebra where
  f := ↾fun _ => false
  h := rfl

private def keep : boolCoalgebra ⟶ boolCoalgebra := 𝟙 _

-- The parallel maps really differ, and their equalizer is a proper singleton.
example : resetFalse ≠ keep := by
  intro h
  have h' : false = true := congrArg (fun f : boolCoalgebra ⟶ boolCoalgebra => f.f true) h
  cases h'

private def carrierι : PUnit ⟶ taggedCarrier.obj boolCoalgebra :=
  ↾fun _ => (PUnit.unit, false)

private def splitCarrierEqualizer :
    IsSplitEqualizer (taggedCarrier.map resetFalse) (taggedCarrier.map keep) carrierι where
  leftRetraction := ↾fun _ => PUnit.unit
  rightRetraction := 𝟙 _
  condition := by ext x; rfl
  ι_leftRetraction := by ext x
  bottom_rightRetraction := by ext p; rfl
  top_rightRetraction := by
    ext p
    rcases p with ⟨⟨⟩, x⟩
    rfl

-- No cosplitness hypothesis is assumed: both retractions and their four laws are supplied.
private instance : taggedCarrier.IsCosplitPair resetFalse keep where
  splittable := ⟨PUnit, carrierι, ⟨splitCarrierEqualizer⟩⟩

private def pair := parallelPair resetFalse keep

private def carrierCone : Cone (pair ⋙ taggedCarrier) :=
  (Cone.postcompose (diagramIsoParallelPair (pair ⋙ taggedCarrier)).inv).obj
    splitCarrierEqualizer.asFork

private def carrierIsLimit : IsLimit carrierCone :=
  (IsLimit.postcomposeInvEquiv (diagramIsoParallelPair (pair ⋙ taggedCarrier))
    splitCarrierEqualizer.asFork).symm splitCarrierEqualizer.isEqualizer

-- Use this copresentation's creation result, rather than another source of equalizers.
private def created : LiftsToLimit pair taggedCarrier carrierCone carrierIsLimit := by
  letI : CreatesLimit pair taggedCarrier :=
    taggedPresentation.createsCosplitEqualizer resetFalse keep
  exact liftsToLimitOfCreates pair taggedCarrier carrierCone carrierIsLimit

example : IsLimit created.liftedCone := created.makesLimit

-- The returned cone's carrier is identified with the explicit singleton equalizer. Along
-- the inverse point isomorphism, both legs are the expected inclusion (unit,false).
private theorem createdCarrier_zero :
    taggedCarrier.map (created.liftedCone.π.app WalkingParallelPair.zero)
      (created.validLift.inv.hom PUnit.unit) = (PUnit.unit, false) := by
  have h := created.validLift.inv.w WalkingParallelPair.zero
  exact congrArg (fun f : PUnit ⟶ taggedCarrier.obj boolCoalgebra => f PUnit.unit) h

example :
    taggedCarrier.map (created.liftedCone.π.app WalkingParallelPair.one)
      (created.validLift.inv.hom PUnit.unit) = (PUnit.unit, false) := by
  have h := created.validLift.inv.w WalkingParallelPair.one
  exact congrArg (fun f : PUnit ⟶ taggedCarrier.obj boolCoalgebra => f PUnit.unit) h

-- Removing the tag through the chosen forgetIso recovers the actual coalgebra cone leg.
example : (created.liftedCone.π.app WalkingParallelPair.zero).f
    (taggedPresentation.forgetIso.inv.app created.liftedCone.pt
      (created.validLift.inv.hom PUnit.unit)) = false :=
  congrArg Prod.snd createdCarrier_zero

example : created.validLift.hom.hom (created.validLift.inv.hom PUnit.unit) = PUnit.unit :=
  congrArg (fun f : PUnit ⟶ PUnit => f PUnit.unit)
    (congrArg ConeMorphism.hom created.validLift.inv_hom_id)

end CoEilenbergMooreTests.CosplitCreation
