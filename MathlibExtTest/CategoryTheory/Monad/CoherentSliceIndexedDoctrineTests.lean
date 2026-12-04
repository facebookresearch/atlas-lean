/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Monad.CoherentSliceIndexedDoctrine
import MathlibExt.CategoryTheory.Comma.Over.PullbackPseudofunctor
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Pullback of slices and indexed families of monads and comonads on slices

Tests check that the pullback pseudofunctor acts by `Over.pullback` with Mathlib's identity and
composition isomorphisms, exercise its coherence equations under pullbacks along the given arrows
only, evaluate the forgetful and
identity-monad pseudofunctors, and inhabit indexed families of monads and comonads on the slices
of an arbitrary category with pullbacks. For these witnesses, substitution is the literal
pullback functor, the families' identity and composition constraints have the carrier components
of `Over.pullbackId` and `Over.pullbackComp`, and the identity and composition coherence of the
carrier identification is instantiated, including for the slices of `Type`.
-/

open CategoryTheory Limits Opposite

noncomputable section

universe w v u

namespace CoherentSliceIndexedDoctrineTests.Pullback

section Along

variable {C : Type u} [Category.{v} C]

-- Pullbacks along identities exist in every category.
attribute [local instance] hasPullback_of_right_iso

-- The unit equations need only pullbacks along the given arrow.
example {X Y : C} (c : X ⟶ Y) [HasPullbacksAlong c] (E : Over Y) :
    (Over.pullbackComp c (𝟙 Y)).hom.app E ≫ (Over.pullback c).map (Over.pullbackId.hom.app E) =
      eqToHom (by simp) := by
  have h := congrArg (fun τ => τ.app E) (Over.pullbackComp_comp_id c)
  simpa using h

example {X Y : C} (c : X ⟶ Y) [HasPullbacksAlong c] (E : Over Y) :
    (Over.pullbackComp (𝟙 X) c).hom.app E ≫ Over.pullbackId.hom.app ((Over.pullback c).obj E) =
      eqToHom (by simp) := by
  have h := congrArg (fun τ => τ.app E) (Over.pullbackComp_id_comp c)
  simpa using h

-- Associativity of the compositors, which also needs only pullbacks along the given arrows.
example {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    [HasPullbacksAlong a] [HasPullbacksAlong b] [HasPullbacksAlong c] (E : Over Z) :
    (Over.pullbackComp a (b ≫ c)).hom.app E ≫
        (Over.pullback a).map ((Over.pullbackComp b c).hom.app E) =
      (Over.pullbackAssociator a b c).hom.app E ≫ (Over.pullbackComp (a ≫ b) c).hom.app E ≫
        (Over.pullbackComp a b).hom.app ((Over.pullback c).obj E) :=
  Over.pullbackComp_associativity a b c E

end Along

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

-- The pseudofunctor acts by pullback, with Mathlib's identity and composition isomorphisms.
example {X Y : C} (f : X ⟶ Y) :
    (Over.pullbackPseudofunctor C).map ⟨f.op⟩ = (Over.pullback f).toCatHom := rfl

example (X : C) :
    (Over.pullbackPseudofunctor C).mapId ⟨op X⟩ = Cat.Hom.isoMk Over.pullbackId := rfl

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Over.pullbackPseudofunctor C).mapComp ⟨g.op⟩ ⟨f.op⟩ =
      Cat.Hom.isoMk (Over.pullbackComp f g) := rfl

example (X : C) : ((Over.pullbackPseudofunctor C).obj ⟨op X⟩ : Type _) = Over X := rfl

-- The associativity constraint of the pseudofunctor, at a slice object.
example {W X Y Z : C} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (E : Over Z) :
    ((Over.pullbackPseudofunctor C).mapComp ⟨(b ≫ c).op⟩ ⟨a.op⟩).hom.toNatTrans.app E ≫
        (Over.pullback a).map
          (((Over.pullbackPseudofunctor C).mapComp ⟨c.op⟩ ⟨b.op⟩).hom.toNatTrans.app E) =
      (Over.pullbackAssociator a b c).hom.app E ≫ (Over.pullbackComp (a ≫ b) c).hom.app E ≫
        (Over.pullbackComp a b).hom.app ((Over.pullback c).obj E) :=
  Over.pullbackComp_associativity a b c E

end CoherentSliceIndexedDoctrineTests.Pullback

namespace CoherentSliceIndexedDoctrineTests.Forget

open Bicategory.LaxTrans (MonadBicat)
open Bicategory.OplaxTrans (ComonadBicat)

variable {B : Type u} [Bicategory.{w, v} B]

section

open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans

example (X : MonadBicat B) : (MonadBicat.forget B).obj X = X.obj ⟨⟨PUnit.unit⟩⟩ := rfl

example {X Y : MonadBicat B} (M : X ⟶ Y) :
    (MonadBicat.forget B).map M = M.app ⟨⟨PUnit.unit⟩⟩ := rfl

example (X : MonadBicat B) :
    ((MonadBicat.forget B).mapId X).hom = 𝟙 (𝟙 (X.obj ⟨⟨PUnit.unit⟩⟩)) := rfl

example {X Y Z : MonadBicat B} (M : X ⟶ Y) (N : Y ⟶ Z) :
    ((MonadBicat.forget B).mapComp M N).inv =
      𝟙 (M.app ⟨⟨PUnit.unit⟩⟩ ≫ N.app ⟨⟨PUnit.unit⟩⟩) := rfl

-- Identity monads: the forgetful pseudofunctor recovers objects and 1-morphisms.
example (a : B) : (MonadBicat.forget B).obj ((MonadBicat.identity B).obj a) = a := rfl

example {a b : B} (f : a ⟶ b) :
    (MonadBicat.forget B).map ((MonadBicat.identity B).map f) = f := rfl

example {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    (MonadBicat.forget B).map₂ ((MonadBicat.identity B).map₂ θ) = θ := rfl

example {a b : B} (f : a ⟶ b) :
    ((MonadBicat.identity B).map f).naturality (𝟙 ⟨⟨PUnit.unit⟩⟩) =
      (Bicategory.rightUnitor f).hom ≫ (Bicategory.leftUnitor f).inv := rfl

-- In `Cat`, the identity monad on `X` evaluates to Mathlib's `Monad.id X`.
example (X : Cat.{v, u}) : MonadBicat.monad ((MonadBicat.identity Cat).obj X) = Monad.id X :=
  rfl

end

section

open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans

example (X : ComonadBicat B) : (ComonadBicat.forget B).obj X = X.obj := rfl

example {X Y : ComonadBicat B} (M : X ⟶ Y) :
    (ComonadBicat.forget B).map M = M.app ⟨⟨PUnit.unit⟩⟩ := rfl

example (a : B) : (ComonadBicat.forget B).obj ((ComonadBicat.identity B).obj a) = a := rfl

example {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) :
    (ComonadBicat.forget B).map₂ ((ComonadBicat.identity B).map₂ θ) = θ := rfl

example {a b : B} (f : a ⟶ b) :
    ((ComonadBicat.identity B).map f).naturality (𝟙 ⟨⟨PUnit.unit⟩⟩) =
      (Bicategory.leftUnitor f).hom ≫ (Bicategory.rightUnitor f).inv := rfl

-- The identity comonad is Mathlib's comonad on the monoidal unit, and evaluates to
-- `Comonad.id X` in `Cat`.
example (a : B) : (ComonadBicat.identity B).obj a = ComonadBicat.mkOfComonad (𝟙 a) := rfl

example (X : Cat.{v, u}) : ((ComonadBicat.identity Cat).obj X).comonad = Comonad.id X := rfl

end

end CoherentSliceIndexedDoctrineTests.Forget

namespace CoherentSliceIndexedDoctrineTests.Slices

open Bicategory.LaxTrans (MonadBicat)
open Bicategory.OplaxTrans (ComonadBicat)
open scoped Bicategory.LaxTrans.MonadBicat Lax.LaxTrans Bicategory.OplaxTrans.ComonadBicat
  Oplax.OplaxTrans

variable (C : Type u) [Category.{v} C] [HasPullbacks C]

/-- The identity monads on the slices of `C`, reindexed by pullback. -/
abbrev sliceMonads : Monad.EMDoctrine.IndexedMonadFamilyOn (Over.pullbackPseudofunctor C) :=
  Monad.EMDoctrine.IndexedMonadFamilyOn.identity _

/-- The identity comonads on the slices of `C`, reindexed by pullback. -/
abbrev sliceComonads :
    Comonad.CoEMDoctrine.IndexedComonadFamilyOn (Over.pullbackPseudofunctor C) :=
  Comonad.CoEMDoctrine.IndexedComonadFamilyOn.identity _

variable {C}

-- Substitution along `f` on carriers is the literal pullback functor.
example {X Y : C} (f : X ⟶ Y) :
    Monad.EMDoctrine.OneCell.carrier ((sliceMonads C).toPseudofunctor.map ⟨f.op⟩) =
      Over.pullback f := rfl

example {X Y : C} (f : X ⟶ Y) :
    Comonad.CoEMDoctrine.OneCell.carrier ((sliceComonads C).toPseudofunctor.map ⟨f.op⟩) =
      Over.pullback f := rfl

-- The families' identity and composition constraints have the carrier components of
-- `Over.pullbackId` and `Over.pullbackComp`.
example (X : C) (A : Over X) :
    (Monad.EMDoctrine.TwoCell.carrier ((sliceMonads C).toPseudofunctor.mapId ⟨op X⟩).hom).app A =
      Over.pullbackId.hom.app A ≫ 𝟙 A := rfl

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    (Monad.EMDoctrine.TwoCell.carrier
        ((sliceMonads C).toPseudofunctor.mapComp ⟨g.op⟩ ⟨f.op⟩).hom).app A =
      (Over.pullbackComp f g).hom.app A ≫ 𝟙 _ := rfl

example (X : C) (A : Over X) :
    (Comonad.CoEMDoctrine.TwoCell.carrier
        ((sliceComonads C).toPseudofunctor.mapId ⟨op X⟩).hom).app A =
      Over.pullbackId.hom.app A ≫ 𝟙 A := rfl

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    (Comonad.CoEMDoctrine.TwoCell.carrier
        ((sliceComonads C).toPseudofunctor.mapComp ⟨g.op⟩ ⟨f.op⟩).hom).app A =
      (Over.pullbackComp f g).hom.app A ≫ 𝟙 _ := rfl

-- The carrier identification has identity components, and its reindexing isomorphisms have
-- identity components in both directions.
example (X : C) : ((sliceMonads C).toIndexedCategory.app ⟨op X⟩).toFunctor = 𝟭 (Over X) := rfl

example {X Y : C} (f : X ⟶ Y) (A : Over Y) :
    ((sliceMonads C).reindexIso ⟨f.op⟩).hom.app A = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

example {X Y : C} (f : X ⟶ Y) (A : Over Y) :
    ((sliceComonads C).reindexIso ⟨f.op⟩).inv.app A = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.id_comp _

-- The identity and composition coherence of the identification, at the slice witnesses.
example (X : C) (A : Over X) :
    ((sliceMonads C).reindexIso (𝟙 (⟨op X⟩ : LocallyDiscrete Cᵒᵖ))).hom.app A ≫
        Over.pullbackId.hom.app A =
      Over.pullbackId.hom.app A ≫ 𝟙 A :=
  (sliceMonads C).reindexIso_id_hom_app ⟨op X⟩ A

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((sliceMonads C).reindexIso (⟨g.op⟩ ≫ ⟨f.op⟩)).hom.app A ≫
        (Over.pullbackComp f g).hom.app A =
      ((Over.pullbackComp f g).hom.app A ≫ 𝟙 _) ≫
        ((sliceMonads C).reindexIso ⟨f.op⟩).hom.app ((Over.pullback g).obj A) ≫
          (Over.pullback f).map (((sliceMonads C).reindexIso ⟨g.op⟩).hom.app A) :=
  (sliceMonads C).reindexIso_comp_hom_app ⟨g.op⟩ ⟨f.op⟩ A

example (X : C) (A : Over X) :
    ((sliceComonads C).reindexIso (𝟙 (⟨op X⟩ : LocallyDiscrete Cᵒᵖ))).hom.app A ≫
        Over.pullbackId.hom.app A =
      Over.pullbackId.hom.app A ≫ 𝟙 A :=
  (sliceComonads C).reindexIso_id_hom_app ⟨op X⟩ A

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : Over Z) :
    ((sliceComonads C).reindexIso (⟨g.op⟩ ≫ ⟨f.op⟩)).hom.app A ≫
        (Over.pullbackComp f g).hom.app A =
      ((Over.pullbackComp f g).hom.app A ≫ 𝟙 _) ≫
        ((sliceComonads C).reindexIso ⟨f.op⟩).hom.app ((Over.pullback g).obj A) ≫
          (Over.pullback f).map (((sliceComonads C).reindexIso ⟨g.op⟩).hom.app A) :=
  (sliceComonads C).reindexIso_comp_hom_app ⟨g.op⟩ ⟨f.op⟩ A

-- The components of the identification are equivalences with the slices.
example (X : C) : MonadBicat.carrier ((sliceMonads C).toPseudofunctor.obj ⟨op X⟩) ≌ Over X :=
  have := (sliceMonads C).isEquivalence ⟨op X⟩
  ((sliceMonads C).toIndexedCategory.app ⟨op X⟩).toFunctor.asEquivalence

-- Pullback carries free algebras and cofree coalgebras to free algebras and cofree coalgebras.
example {X Y : C} (f : X ⟶ Y) (A : Over Y) :
    Monad.Algebra.Hom.f (((sliceMonads C).freeBaseChangeIso ⟨f.op⟩).hom.app A) =
      (Monad.EMDoctrine.OneCell.baseChange
        ((sliceMonads C).toPseudofunctor.map ⟨f.op⟩)).comparison.app A := rfl

example {X Y : C} (f : X ⟶ Y) (A : Over Y) :
    Comonad.Coalgebra.Hom.f (((sliceComonads C).cofreeBaseChangeIso ⟨f.op⟩).hom.app A) =
      (Comonad.CoEMDoctrine.OneCell.baseChange
        ((sliceComonads C).toPseudofunctor.map ⟨f.op⟩)).comparison.app A := rfl

example (X : C) :
    ((Comonad.CoEMDoctrine.coalgebraSemantics (sliceComonads C).toPseudofunctor).obj ⟨op X⟩ :
      Type _) = (Comonad.id (Over X)).Coalgebra := rfl

-- The witnesses are inhabited for the slices of `Type`, where substitution along the map from
-- `Bool` to a point is pullback from the slice over the point to the slice over `Bool`.
example : Monad.EMDoctrine.OneCell.carrier
      ((sliceMonads (Type u)).toPseudofunctor.map
        ⟨(TypeCat.ofHom (fun _ => PUnit.unit) : ULift.{u} Bool ⟶ PUnit.{u + 1}).op⟩) =
    Over.pullback (TypeCat.ofHom (fun _ => PUnit.unit) : ULift.{u} Bool ⟶ PUnit.{u + 1}) := rfl

end CoherentSliceIndexedDoctrineTests.Slices
