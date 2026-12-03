/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.EilenbergMooreCopresentation
import MathlibExt.CategoryTheory.Monad.EilenbergMooreDoctrine

open CategoryTheory

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Comonad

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

end CategoryTheory.Comonad

namespace CoEMBehavior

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

end CoEMBehavior

namespace CategoryTheory.EilenbergMooreCopresentation

variable {C : Type u₁} [Category.{v₁} C]

private def literal (G : Comonad C) : EilenbergMooreCopresentation G.forget where
  comonad := G
  equivalence := Equivalence.refl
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

end CategoryTheory.EilenbergMooreCopresentation

namespace CategoryTheory.Monad.EMDoctrine

open scoped Lax.LaxTrans Lax.LaxTrans.LaxFunctor

-- Native lax transformations recover ordinary comparison data.
example (C D : Type u₁) [Category.{v₁} C] [Category.{v₁} D]
    (T : Monad C) (S : Monad D) (F : C ⥤ D) (M : EMBaseChange T S F) (A : C) :
    (OneCell.baseChange (OneCell.ofBaseChange M)).comparison.app A = M.comparison.app A := rfl

example (C : Type u₁) [Category.{v₁} C] (T : Monad C) :
    (Object.ofMonad C T).monad = T := Object.ofMonad_monad C T

example (C D : Type u₁) [Category.{v₁} C] [Category.{v₁} D]
    (T : Monad C) (S : Monad D) (F : C ⥤ D) (M : EMBaseChange T S F) (A : T.Algebra) :
    ((OneCell.ofBaseChange M).lift.obj A).A = F.obj A.A := rfl

-- Semantic constraints have identity carrier components in both directions.
example (X : Object.{v₁, u₁}) (A : X.monad.Algebra) :
    Monad.Algebra.Hom.f ((semantics.mapId X).inv.toNatTrans.app A) = 𝟙 A.A := rfl

example {X Y Z : Object.{v₁, u₁}} (M : OneCell X Y) (N : OneCell Y Z) (A : X.monad.Algebra) :
    Monad.Algebra.Hom.f ((semantics.mapComp M N).hom.toNatTrans.app A) = 𝟙 _ := rfl

-- Semantic action on objects and on modifications.
example {X Y : Object.{v₁, u₁}} (M : OneCell X Y) (A : X.monad.Algebra) :
    Monad.Algebra.a ((semantics.map M).toFunctor.obj A) =
      (OneCell.baseChange M).comparison.app A.A ≫ (OneCell.carrier M).map A.a := rfl

example (C D : Type u₁) [Category.{v₁} C] [Category.{v₁} D] (T : Monad C) (S : Monad D)
    {F Q : C ⥤ D} {M : EMBaseChange T S F} {N : EMBaseChange T S Q}
    (α : EMBaseChange.TwoCell M N) (A : (Object.ofMonad C T).monad.Algebra) :
    Monad.Algebra.Hom.f ((semantics.map₂ (TwoCell.ofBaseChange α)).toNatTrans.app A) =
      α.carrier.app A.A := rfl

-- The inverse free-algebra component is the categorical inverse of the comparison.
example {X Y : Object.{v₁, u₁}} (M : OneCell X Y) [IsIso (OneCell.baseChange M).comparison]
    (A : X.carrier) :
    Monad.Algebra.Hom.f ((OneCell.freeIso M).inv.app A) =
      (inv (OneCell.baseChange M).comparison).app A := rfl

example {B : Type} [Bicategory.{0, 0} B] (D : IndexedDoctrine.{0, 0, 0, v₁, u₁} B)
    {b c : B} (f : b ⟶ c) (A : (D.toPseudofunctor.obj b).carrier) :
    Monad.Algebra.Hom.f ((D.freeBaseChangeIso f).inv.app A) =
      (inv (OneCell.baseChange (D.toPseudofunctor.map f)).comparison).app A := rfl

example {B : Type} [Bicategory.{0, 0} B] (D : IndexedDoctrine.{0, 0, 0, v₁, u₁} B) (b : B) :
    (D.algebraSemantics.obj b : Type _) = (D.toPseudofunctor.obj b).monad.Algebra := rfl

example {C : Type u₁} [Category.{v₁} C] [Limits.HasPullbacks C] (D : SliceIndexedDoctrine C)
    {X Y : C} (f : X ⟶ Y) (A : (D.indexed.toPseudofunctor.obj (.mk (.op Y))).carrier) :
    (D.reindexCarrierIso f).hom.app A =
      (D.fiberEquivalence X).functor.map
          ((OneCell.carrier (D.indexed.toPseudofunctor.map (.mk f.op))).map
            ((D.fiberEquivalence Y).unitIso.hom.app A)) ≫
        (D.reindexIso f).hom.app ((D.fiberEquivalence Y).functor.obj A) := by
  simp [SliceIndexedDoctrine.reindexCarrierIso]


-- The lifted doctrinal adjunction's unit is the evaluated semantic unit.
example {X Y : Object.{v₁, u₁}} {f : OneCell X Y} {g : OneCell Y X}
    (A : DoctrinalAdjunction f g) (B : X.monad.Algebra) :
    (A.lift.unit.app B).f =
      (((semantics.mapId X).inv ≫ semantics.map₂ A.unit ≫
        (semantics.mapComp f g).hom).toNatTrans.app B).f := rfl

-- The identity native adjunction lifts to an adjunction on algebra categories.
example (X : Object.{v₁, u₁}) :
    OneCell.lift (𝟙 X) ⊣ OneCell.lift (𝟙 X) :=
  DoctrinalAdjunction.lift (Bicategory.Adjunction.id X)

end CategoryTheory.Monad.EMDoctrine
