/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInversePseudofunctor
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidal
import MathlibExt.CategoryTheory.Bicategory.MonoidalFunctor
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.EndMonoidalTests
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Complete public inverse and endomorphism-monoidal importing client

The full specified object section, selected local Hom inverse functors,
all original comparison Isos and their two directions remain literal.
The same derived inverse pseudofunctor acts on canonical endomorphism
monoidal categories and monoid objects. Reinterpreting that end-map as a
single-object pseudofunctor recovers the same selected unit/compositor.

The complete original EndMonoidalTests module is imported too. These are
source-level public clients; no native or kernel check has been run here.
-/

namespace CategoryTheory.Pseudofunctor.SpecifiedInverseEndMonoidalImportIntegrity

open CategoryTheory Bicategory
open Pseudofunctor.SpecifiedLocalInverse
open scoped Bicategory

universe uB vB wB uC vC wC

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F : B ⥤ᵖ C} (D : F.SpecifiedLocalInverse)

/- The entire inverse and its actual original object/Hom carriers. -/
example : C ⥤ᵖ B := D.pseudofunctor

example (a : C) : D.pseudofunctor.obj a = D.obj a := rfl

example {a b : C} (f : a ⟶ b) :
    D.pseudofunctor.map f = (D.homEquivalence a b).inverse.obj f := rfl

example {a b : C} {f g : a ⟶ b} (alpha : f ⟶ g) :
    D.pseudofunctor.map₂ alpha = (D.homEquivalence a b).inverse.map alpha := rfl

example (a b : C) :
    D.homFunctor a b = (D.homEquivalence a b).inverse := rfl

example (a b : C) :
    (D.forwardEquivalence a b).inverse = D.homFunctor a b := rfl

example (a b : C) :
    D.forward a b = F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj b) ⋙
      Pseudofunctor.homReindex (D.obj_section a) (D.obj_section b) := rfl

example {a b : C} (f : a ⟶ b) :
    D.mapIso f = (D.forwardEquivalence a b).counitIso.app f := rfl

/- Complete original forward constraints and selected inverse lifts. -/
example (a : C) : D.forwardId a =
    (Pseudofunctor.homReindex (D.obj_section a) (D.obj_section a)).mapIso
        (F.mapId (D.obj a)) ≪≫ reindexId (D.obj_section a) := rfl

example {a b c : C} (f : D.obj a ⟶ D.obj b) (g : D.obj b ⟶ D.obj c) :
    D.forwardComp f g =
      (Pseudofunctor.homReindex (D.obj_section a) (D.obj_section c)).mapIso
          (F.mapComp f g) ≪≫
        reindexComp (D.obj_section a) (D.obj_section b) (D.obj_section c)
          (F.map f) (F.map g) := rfl

example (a : C) : D.mapIdImage a = D.mapIso (𝟙 a) ≪≫ (D.forwardId a).symm := rfl

example (a : C) : D.mapId a =
    (D.forwardEquivalence a a).fullyFaithfulFunctor.preimageIso (D.mapIdImage a) := rfl

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : D.mapComp f g =
    (D.forwardEquivalence a c).fullyFaithfulFunctor.preimageIso (D.mapCompImage f g) := rfl

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : D.mapCompImage f g =
    D.mapIso (f ≫ g) ≪≫
      (Bicategory.whiskerLeftIso _ (D.mapIso g).symm ≪≫
        Bicategory.whiskerRightIso (D.mapIso f).symm _) ≪≫
      (D.forwardComp (D.prelax.map f) (D.prelax.map g)).symm := rfl

/- Every public construction theorem remains available at its full Type. -/
example {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    D.prelax.map₂ (α_ f g h).hom ≫ (D.mapComp f (g ≫ h)).hom ≫
      D.prelax.map f ◁ (D.mapComp g h).hom =
    (D.mapComp (f ≫ g) h).hom ≫ (D.mapComp f g).hom ▷ D.prelax.map h ≫
      (α_ (D.prelax.map f) (D.prelax.map g) (D.prelax.map h)).hom := by
  exact D.associator f g h

example {a b c d : C}
    (f : D.obj a ⟶ D.obj b) (g : D.obj b ⟶ D.obj c) (h : D.obj c ⟶ D.obj d) :
    (D.forward a d).map (α_ f g h).hom ≫
      (D.forwardComp f (g ≫ h)).hom ≫ (D.forward a b).obj f ◁ (D.forwardComp g h).hom =
    (D.forwardComp (f ≫ g) h).hom ≫ (D.forwardComp f g).hom ▷ (D.forward c d).obj h ≫
      (α_ ((D.forward a b).obj f) ((D.forward b c).obj g) ((D.forward c d).obj h)).hom := by
  exact D.forward_associator f g h

example {a b c : C} {f f' : D.obj a ⟶ D.obj b}
    (α : f ⟶ f') (g : D.obj b ⟶ D.obj c) :
    (D.forward a c).map (α ▷ g) ≫ (D.forwardComp f' g).hom =
      (D.forwardComp f g).hom ≫ (D.forward a b).map α ▷ (D.forward b c).obj g := by
  exact D.forwardComp_naturality_left α g

example {a b c : C} (f : D.obj a ⟶ D.obj b)
    {g g' : D.obj b ⟶ D.obj c} (α : g ⟶ g') :
    (D.forward a c).map (f ◁ α) ≫ (D.forwardComp f g').hom =
      (D.forwardComp f g).hom ≫ (D.forward a b).obj f ◁ (D.forward b c).map α := by
  exact D.forwardComp_naturality_right f α

example {a b : C} (f : D.obj a ⟶ D.obj b) :
    (D.forward a b).map (λ_ f).hom =
      (D.forwardComp (𝟙 (D.obj a)) f).hom ≫
        (D.forwardId a).hom ▷ (D.forward a b).obj f ≫ (λ_ ((D.forward a b).obj f)).hom := by
  exact D.forward_left_unit f

example {a b : C} (f : D.obj a ⟶ D.obj b) :
    (D.forward a b).map (ρ_ f).hom =
      (D.forwardComp f (𝟙 (D.obj b))).hom ≫
        (D.forward a b).obj f ◁ (D.forwardId b).hom ≫ (ρ_ ((D.forward a b).obj f)).hom := by
  exact D.forward_right_unit f

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj c) ⋙
      Pseudofunctor.homReindex (D.obj_section a) (D.obj_section c)).map (D.mapComp f g).hom ≫
      (D.forwardComp (D.prelax.map f) (D.prelax.map g)).hom ≫
      (D.mapIso f).hom ▷
        (F.toPrelaxFunctor.mapFunctor (D.obj b) (D.obj c) ⋙
          Pseudofunctor.homReindex (D.obj_section b) (D.obj_section c)).obj (D.prelax.map g) ≫
      f ◁ (D.mapIso g).hom = (D.mapIso (f ≫ g)).hom := by
  exact D.mapComp_counit f g

example {a b : C} {f g : a ⟶ b} (α : f ⟶ g) :
    (F.toPrelaxFunctor.mapFunctor (D.obj a) (D.obj b) ⋙
      Pseudofunctor.homReindex (D.obj_section a) (D.obj_section b)).map (D.prelax.map₂ α) ≫
        (D.mapIso g).hom = (D.mapIso f).hom ≫ α := by
  exact D.mapIso_naturality α

example {a b c : C} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    D.prelax.map₂ (α ▷ g) ≫ (D.mapComp f' g).hom =
      (D.mapComp f g).hom ≫ D.prelax.map₂ α ▷ D.prelax.map g := by
  exact D.mapComp_naturality_left α g

example {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (α : g ⟶ g') :
    D.prelax.map₂ (f ◁ α) ≫ (D.mapComp f g').hom =
      (D.mapComp f g).hom ≫ D.prelax.map f ◁ D.prelax.map₂ α := by
  exact D.mapComp_naturality_right f α

example : D.pseudofunctor.toPrelaxFunctor = D.prelax := by
  exact D.pseudofunctor_carrier

example (a : C) : D.pseudofunctor.mapId a = D.mapId a := by
  exact D.pseudofunctor_mapId a

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    D.pseudofunctor.mapComp f g = D.mapComp f g := by
  exact D.pseudofunctor_mapComp f g

example (a : C) :
    (D.forwardEquivalence a a).functor.map (D.mapId a).hom = (D.mapIdImage a).hom := by
  exact D.mapId_hom_image a

example (a : C) :
    (D.forwardEquivalence a a).functor.map (D.mapId a).inv = (D.mapIdImage a).inv := by
  exact D.mapId_inv_image a

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forwardEquivalence a c).functor.map (D.mapComp f g).hom = (D.mapCompImage f g).hom := by
  exact D.mapComp_hom_image f g

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forwardEquivalence a c).functor.map (D.mapComp f g).inv = (D.mapCompImage f g).inv := by
  exact D.mapComp_inv_image f g

example {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    (D.forward a c).map (D.mapComp f g).hom = (D.mapCompImage f g).hom := by
  exact D.mapComp_hom_forward f g

example {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).map (α_ (D.prelax.map f) (D.prelax.map g) (D.prelax.map h)).hom ≫
      (D.tripleRight f g h).hom = (D.tripleLeft f g h).hom ≫ (α_ f g h).hom := by
  exact D.triple_associator f g h

example {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).map (D.mapComp f (g ≫ h)).hom ≫
      (D.forward a d).map (D.prelax.map f ◁ (D.mapComp g h).hom) ≫
        (D.tripleRight f g h).hom = (D.mapIso (f ≫ (g ≫ h))).hom := by
  exact D.right_compositor_readback f g h

example {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (D.forward a d).map (D.mapComp (f ≫ g) h).hom ≫
      (D.forward a d).map ((D.mapComp f g).hom ▷ D.prelax.map h) ≫
        (D.tripleLeft f g h).hom = (D.mapIso ((f ≫ g) ≫ h)).hom := by
  exact D.left_compositor_readback f g h

example (a : C) :
    (D.forward a a).map (D.mapId a).hom ≫ (D.forwardId a).hom = (D.mapIso (𝟙 a)).hom := by
  exact D.mapId_counit a

example {a b : C} (f : a ⟶ b) :
    D.prelax.map₂ (λ_ f).hom = (D.mapComp (𝟙 a) f).hom ≫
      (D.mapId a).hom ▷ D.prelax.map f ≫ (λ_ (D.prelax.map f)).hom := by
  exact D.left_unit f

example {a b : C} (f : a ⟶ b) :
    D.prelax.map₂ (ρ_ f).hom = (D.mapComp f (𝟙 b)).hom ≫
      D.prelax.map f ◁ (D.mapId b).hom ≫ (ρ_ (D.prelax.map f)).hom := by
  exact D.right_unit f

/- Canonical endomorphism monoidal inference for the actual inverse. -/
example (a : C) : (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).CoreMonoidal :=
  Pseudofunctor.endMapCoreMonoidal D.pseudofunctor a

example (a : C) : (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).Monoidal :=
  Pseudofunctor.endMapMonoidal D.pseudofunctor a

example (a : C) :
    (Pseudofunctor.endMapCoreMonoidal D.pseudofunctor a).εIso = (D.mapId a).symm := by
  apply Iso.ext
  rfl

example (a : C) (f g : a ⟶ a) :
    (Pseudofunctor.endMapCoreMonoidal D.pseudofunctor a).μIso f g = (D.mapComp f g).symm := by
  apply Iso.ext
  rfl

example (a : C) :
    (Pseudofunctor.endMapCoreMonoidal D.pseudofunctor a).εIso.hom =
      (D.pseudofunctor.mapId a).inv :=
  Pseudofunctor.endMapCoreMonoidal_εIso_hom D.pseudofunctor a

example (a : C) (f g : a ⟶ a) :
    ((Pseudofunctor.endMapCoreMonoidal D.pseudofunctor a).μIso f g).hom =
      (D.pseudofunctor.mapComp f g).inv :=
  Pseudofunctor.endMapCoreMonoidal_μIso_hom D.pseudofunctor a f g

example (a : C) :
    Functor.LaxMonoidal.ε (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a) =
      (D.mapId a).inv := rfl

example (a : C) (f g : a ⟶ a) :
    Functor.LaxMonoidal.μ (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a) f g =
      (D.mapComp f g).inv := rfl

example (a : C) :
    Functor.OplaxMonoidal.η (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a) =
      (D.mapId a).hom := rfl

example (a : C) (f g : a ⟶ a) :
    Functor.OplaxMonoidal.δ (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a) f g =
      (D.mapComp f g).hom := rfl

/- Reinterpreting that SAME end-map preserves the selected PF constraints. -/
example (a : C) :
    MonoidalSingleObj (a ⟶ a) ⥤ᴸ MonoidalSingleObj (D.obj a ⟶ D.obj a) :=
  Functor.monoidalLaxFunctor (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a)

example (a : C) :
    MonoidalSingleObj (a ⟶ a) ⥤ᵖ MonoidalSingleObj (D.obj a ⟶ D.obj a) :=
  Functor.monoidalPseudofunctor (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a)

example (a : C) (f : a ⟶ a) :
    (Functor.monoidalPseudofunctor (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a)).map
        (f : MonoidalSingleObj.star (a ⟶ a) ⟶ MonoidalSingleObj.star (a ⟶ a)) =
      D.pseudofunctor.map f :=
  Functor.monoidalPseudofunctor_map _ f

example (a : C) {f g : a ⟶ a} (alpha : f ⟶ g) :
    (Functor.monoidalPseudofunctor (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a)).map₂
        (alpha : (f : MonoidalSingleObj.star (a ⟶ a) ⟶ MonoidalSingleObj.star (a ⟶ a)) ⟶ g) =
      D.pseudofunctor.map₂ alpha :=
  Functor.monoidalPseudofunctor_map₂ _ alpha

example (a : C) :
    (Functor.monoidalPseudofunctor (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a)).mapId
        (MonoidalSingleObj.star (a ⟶ a)) = (D.mapId a) := by
  rw [Functor.monoidalPseudofunctor_mapId]
  apply Iso.ext
  rfl

example (a : C) (f g : a ⟶ a) :
    (Functor.monoidalPseudofunctor (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a)).mapComp
        (f : MonoidalSingleObj.star (a ⟶ a) ⟶ MonoidalSingleObj.star (a ⟶ a))
        (g : MonoidalSingleObj.star (a ⟶ a) ⟶ MonoidalSingleObj.star (a ⟶ a)) =
      D.mapComp f g := by
  rw [Functor.monoidalPseudofunctor_mapComp]
  apply Iso.ext
  rfl

/- Monoid-object transport uses the genuine pinned mapMon API. -/
example (a : C) : Mon (a ⟶ a) ⥤ Mon (D.obj a ⟶ D.obj a) :=
  (D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).mapMon

example (a : C) (M : Mon (a ⟶ a)) :
    ((D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).mapMon.obj M).X =
      (D.homEquivalence a a).inverse.obj M.X := rfl

example (a : C) (M : Mon (a ⟶ a)) :
    MonObj.one (X := ((D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).mapMon.obj M).X) =
      (D.mapId a).inv ≫ (D.homEquivalence a a).inverse.map (MonObj.one (X := M.X)) := rfl

example (a : C) (M : Mon (a ⟶ a)) :
    MonObj.mul (X := ((D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).mapMon.obj M).X) =
      (D.mapComp M.X M.X).inv ≫
        (D.homEquivalence a a).inverse.map (MonObj.mul (X := M.X)) := rfl

example (a : C) {M N : Mon (a ⟶ a)} (f : M ⟶ N) :
    ((D.pseudofunctor.toPrelaxFunctor.mapFunctor a a).mapMon.map f).hom =
      (D.homEquivalence a a).inverse.map f.hom := rfl

end CategoryTheory.Pseudofunctor.SpecifiedInverseEndMonoidalImportIntegrity

namespace CategoryTheory.Bicategory.SpecifiedInverseWholePastingImportIntegrity

open CategoryTheory Bicategory
open scoped Bicategory
universe u v w
variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}
  {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {p q : a ⟶ c}

example (kappa : p ≅ f ≫ g) (kf : f' ≅ f) (kg : g' ≅ g) (P : q ≅ f' ≫ g') :
    (kappa.hom ≫ f ◁ kg.inv ≫ kf.inv ▷ g' ≫ P.inv) ≫ P.hom ≫
      kf.hom ▷ g' ≫ f ◁ kg.hom = kappa.hom :=
  localInverseCounitPasting kappa kf kg P

example (kf : f' ≅ f) (kg : g' ≅ g) (kh : h' ≅ h) :
    localCounitTripleRight kf kg kh =
      Bicategory.whiskerRightIso kf (g' ≫ h') ≪≫
        Bicategory.whiskerLeftIso f
          (Bicategory.whiskerRightIso kg h' ≪≫ Bicategory.whiskerLeftIso g kh) := rfl

example (kf : f' ≅ f) (kg : g' ≅ g) (kh : h' ≅ h) :
    localCounitTripleLeft kf kg kh =
      Bicategory.whiskerRightIso
          (Bicategory.whiskerRightIso kf g' ≪≫ Bicategory.whiskerLeftIso f kg) h' ≪≫
        Bicategory.whiskerLeftIso (f ≫ g) kh := rfl

example (kf : f' ≅ f) (kg : g' ≅ g) (kh : h' ≅ h) :
    (α_ f' g' h').hom ≫ (localCounitTripleRight kf kg kh).hom =
      (localCounitTripleLeft kf kg kh).hom ≫ (α_ f g h).hom :=
  localCounitTriple_associator kf kg kh

end CategoryTheory.Bicategory.SpecifiedInverseWholePastingImportIntegrity
