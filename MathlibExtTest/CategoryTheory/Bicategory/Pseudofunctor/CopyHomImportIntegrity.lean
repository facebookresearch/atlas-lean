/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CopyHom
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EvaluationAt

/-!
# Literal hom replacement and point-evaluation clients

The two bicategories have independent object, one-cell and two-cell universes.
The clients retain the complete chosen comparison Isos and all five weak laws.
Specified hom functors are checked as whole functors, not just object maps.
The point-evaluation examples use the actual strict evaluator and weak target
unitors; they do not introduce a replacement evaluation construction.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.CopyHomImportIntegrity

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

section ChosenHomObjects

variable (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (φ : ∀ {a b : A} (f : a ⟶ b), m f ≅ F.map f)

example : PrelaxFunctor A B := copyHomPrelax F m φ

example (a : A) : (copyHomPrelax F m φ).obj a = F.obj a := rfl

example {a b : A} (f : a ⟶ b) : (copyHomPrelax F m φ).map f = m f := rfl

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHomPrelax F m φ).map₂ η = (φ f).hom ≫ F.map₂ η ≫ (φ g).inv := rfl

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    F.map f ≫ F.map g ≅ m f ≫ m g := copyHomPair F m φ f g

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    copyHomPair F m φ f g =
      whiskerRightIso (φ f).symm (F.map g) ≪≫ whiskerLeftIso (m f) (φ g).symm := rfl

example (a : A) : m (𝟙 a) ≅ 𝟙 (F.obj a) := copyHomId F m φ a

example (a : A) : copyHomId F m φ a = φ (𝟙 a) ≪≫ F.mapId a := rfl

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    m (f ≫ g) ≅ m f ≫ m g := copyHomComp F m φ f g

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    copyHomComp F m φ f g =
      φ (f ≫ g) ≪≫ F.mapComp f g ≪≫ copyHomPair F m φ f g := rfl

example : A ⥤ᵖ B := copyHom F m φ

example (a : A) : (copyHom F m φ).obj a = F.obj a := copyHom_obj F m φ a

example {a b : A} (f : a ⟶ b) : (copyHom F m φ).map f = m f := copyHom_map F m φ f

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHom F m φ).map₂ η = (φ f).hom ≫ F.map₂ η ≫ (φ g).inv :=
  copyHom_map₂ F m φ η

example (a : A) : (copyHom F m φ).mapId a = φ (𝟙 a) ≪≫ F.mapId a :=
  copyHom_mapId F m φ a

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (copyHom F m φ).mapComp f g =
      φ (f ≫ g) ≪≫ F.mapComp f g ≪≫
        (whiskerRightIso (φ f).symm (F.map g) ≪≫
          whiskerLeftIso (m f) (φ g).symm) := copyHom_mapComp F m φ f g

example {a b c : A} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (copyHom F m φ).map₂ (f ◁ η) =
      (copyHomComp F m φ f g).hom ≫ m f ◁ (copyHom F m φ).map₂ η ≫
        (copyHomComp F m φ f h).inv := (copyHom F m φ).map₂_whisker_left f η

example {a b c : A} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (copyHom F m φ).map₂ (η ▷ h) =
      (copyHomComp F m φ f h).hom ≫ (copyHom F m φ).map₂ η ▷ m h ≫
        (copyHomComp F m φ g h).inv := (copyHom F m φ).map₂_whisker_right η h

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (copyHom F m φ).map₂ (α_ f g h).hom =
      (copyHomComp F m φ (f ≫ g) h).hom ≫
        (copyHomComp F m φ f g).hom ▷ m h ≫ (α_ (m f) (m g) (m h)).hom ≫
        m f ◁ (copyHomComp F m φ g h).inv ≫
        (copyHomComp F m φ f (g ≫ h)).inv := (copyHom F m φ).map₂_associator f g h

example {a b : A} (f : a ⟶ b) :
    (copyHom F m φ).map₂ (λ_ f).hom =
      (copyHomComp F m φ (𝟙 a) f).hom ≫
        (copyHomId F m φ a).hom ▷ m f ≫ (λ_ (m f)).hom :=
  (copyHom F m φ).map₂_left_unitor f

example {a b : A} (f : a ⟶ b) :
    (copyHom F m φ).map₂ (ρ_ f).hom =
      (copyHomComp F m φ f (𝟙 b)).hom ≫
        m f ◁ (copyHomId F m φ b).hom ≫ (ρ_ (m f)).hom :=
  (copyHom F m φ).map₂_right_unitor f

example (a b : A) :
    F.toPrelaxFunctor.mapFunctor a b ≅
      (copyHom F m φ).toPrelaxFunctor.mapFunctor a b := copyHomMapFunctorIso F m φ a b

example (a b : A) (f : a ⟶ b) :
    (copyHomMapFunctorIso F m φ a b).hom.app f = (φ f).inv :=
  copyHomMapFunctorIso_hom_app F m φ a b f

example (a b : A) (f : a ⟶ b) :
    (copyHomMapFunctorIso F m φ a b).inv.app f = (φ f).hom :=
  copyHomMapFunctorIso_inv_app F m φ a b f

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ≫ (copyHomMapFunctorIso F m φ a b).hom.app g =
      (copyHomMapFunctorIso F m φ a b).hom.app f ≫ (copyHom F m φ).map₂ η :=
  (copyHomMapFunctorIso F m φ a b).hom.naturality η

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHom F m φ).map₂ η ≫ (copyHomMapFunctorIso F m φ a b).inv.app g =
      (copyHomMapFunctorIso F m φ a b).inv.app f ≫ F.map₂ η :=
  (copyHomMapFunctorIso F m φ a b).inv.naturality η

end ChosenHomObjects

section LiteralHomFunctors

variable (F : A ⥤ᵖ B)
  (H : ∀ a b : A, (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b))
  (ι : ∀ a b : A, H a b ≅ F.toPrelaxFunctor.mapFunctor a b)

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHom F (fun {a b} f => (H a b).obj f)
      (fun {a b} f => (ι a b).app f)).map₂ η = (H a b).map η :=
  copyHom_map₂_of_homFunctorIso F H ι η

example : A ⥤ᵖ B := copyHomOfHomFunctors F H ι

example (a b : A) :
    (copyHomOfHomFunctors F H ι).toPrelaxFunctor.mapFunctor a b = H a b :=
  copyHomOfHomFunctors_mapFunctor F H ι a b

example {a b : A} (f : a ⟶ b) :
    (copyHomOfHomFunctors F H ι).map f = (H a b).obj f := rfl

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHomOfHomFunctors F H ι).map₂ η = (H a b).map η := rfl

example (a : A) :
    (copyHomOfHomFunctors F H ι).mapId a = (ι a a).app (𝟙 a) ≪≫ F.mapId a :=
  copyHomOfHomFunctors_mapId F H ι a

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (copyHomOfHomFunctors F H ι).mapComp f g =
      (ι a c).app (f ≫ g) ≪≫ F.mapComp f g ≪≫
        copyHomPair F (fun {a b} f => (H a b).obj f)
          (fun {a b} f => (ι a b).app f) f g := copyHomOfHomFunctors_mapComp F H ι f g

example :
    copyHomOfHomFunctors F H ι =
      copyHom F (fun {a b} f => (H a b).obj f) (fun {a b} f => (ι a b).app f) :=
  copyHomOfHomFunctors_eq_copyHom F H ι

example {a b c : A} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    (H a c).map (f ◁ η) =
      ((copyHomOfHomFunctors F H ι).mapComp f g).hom ≫
        (H a b).obj f ◁ (H b c).map η ≫
        ((copyHomOfHomFunctors F H ι).mapComp f h).inv :=
  (copyHomOfHomFunctors F H ι).map₂_whisker_left f η

example {a b c : A} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    (H a c).map (η ▷ h) =
      ((copyHomOfHomFunctors F H ι).mapComp f h).hom ≫
        (H a b).map η ▷ (H b c).obj h ≫
        ((copyHomOfHomFunctors F H ι).mapComp g h).inv :=
  (copyHomOfHomFunctors F H ι).map₂_whisker_right η h

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (H a d).map (α_ f g h).hom =
      ((copyHomOfHomFunctors F H ι).mapComp (f ≫ g) h).hom ≫
        ((copyHomOfHomFunctors F H ι).mapComp f g).hom ▷ (H c d).obj h ≫
        (α_ ((H a b).obj f) ((H b c).obj g) ((H c d).obj h)).hom ≫
        (H a b).obj f ◁ ((copyHomOfHomFunctors F H ι).mapComp g h).inv ≫
        ((copyHomOfHomFunctors F H ι).mapComp f (g ≫ h)).inv :=
  (copyHomOfHomFunctors F H ι).map₂_associator f g h

example {a b : A} (f : a ⟶ b) :
    (H a b).map (λ_ f).hom =
      ((copyHomOfHomFunctors F H ι).mapComp (𝟙 a) f).hom ≫
        ((copyHomOfHomFunctors F H ι).mapId a).hom ▷ (H a b).obj f ≫
        (λ_ ((H a b).obj f)).hom := (copyHomOfHomFunctors F H ι).map₂_left_unitor f

example {a b : A} (f : a ⟶ b) :
    (H a b).map (ρ_ f).hom =
      ((copyHomOfHomFunctors F H ι).mapComp f (𝟙 b)).hom ≫
        (H a b).obj f ◁ ((copyHomOfHomFunctors F H ι).mapId b).hom ≫
        (ρ_ ((H a b).obj f)).hom := (copyHomOfHomFunctors F H ι).map₂_right_unitor f

end LiteralHomFunctors

section PointEvaluation

local instance copyHomStrongTransCategory (F G : A ⥤ᵖ B) : Category (F.StrongTrans G) :=
  @StrongTrans.homCategory A _ B _ F G

variable (a : A)

example : (A ⥤ᵖ B) ⥤ᵖ B :=
  copyHom (evaluationAt (C := B) a).toPseudofunctor
    (fun {F _} η => 𝟙 (F.obj a) ≫ η.app a) (fun η => λ_ (η.app a))

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (copyHom (evaluationAt (C := B) a).toPseudofunctor
      (fun {F _} η => 𝟙 (F.obj a) ≫ η.app a) (fun η => λ_ (η.app a))).map η =
        𝟙 (F.obj a) ≫ η.app a := rfl

example {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (Γ : η ⟶ θ) :
    (copyHom (evaluationAt (C := B) a).toPseudofunctor
      (fun {F _} η => 𝟙 (F.obj a) ≫ η.app a) (fun η => λ_ (η.app a))).map₂ Γ =
        (λ_ (η.app a)).hom ≫ Γ.as.app a ≫ (λ_ (θ.app a)).inv := rfl

example (F : A ⥤ᵖ B) :
    (copyHom (evaluationAt (C := B) a).toPseudofunctor
      (fun {F _} η => 𝟙 (F.obj a) ≫ η.app a) (fun η => λ_ (η.app a))).mapId F =
        λ_ (𝟙 (F.obj a)) ≪≫ Iso.refl (𝟙 (F.obj a)) := rfl

example {F G H : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ H) :
    (copyHom (evaluationAt (C := B) a).toPseudofunctor
      (fun {F _} η => 𝟙 (F.obj a) ≫ η.app a) (fun η => λ_ (η.app a))).mapComp η θ =
        λ_ (η.app a ≫ θ.app a) ≪≫ Iso.refl (η.app a ≫ θ.app a) ≪≫
          (whiskerRightIso (λ_ (η.app a)).symm (θ.app a) ≪≫
            whiskerLeftIso (𝟙 (F.obj a) ≫ η.app a) (λ_ (θ.app a)).symm) := rfl

example :
    copyHomOfHomFunctors (evaluationAt (C := B) a).toPseudofunctor
      (fun F G => StrongTrans.appFunctor F G a)
      (fun F G => Iso.refl (StrongTrans.appFunctor F G a)) =
        copyHom (evaluationAt (C := B) a).toPseudofunctor
          (fun {F G} η => (StrongTrans.appFunctor F G a).obj η)
          (fun {F G} η => (Iso.refl (StrongTrans.appFunctor F G a)).app η) :=
  copyHomOfHomFunctors_eq_copyHom (evaluationAt (C := B) a).toPseudofunctor
    (fun F G => StrongTrans.appFunctor F G a)
      (fun F G => Iso.refl (StrongTrans.appFunctor F G a))

example (F G : A ⥤ᵖ B) :
    (copyHomOfHomFunctors (evaluationAt (C := B) a).toPseudofunctor
      (fun F G => StrongTrans.appFunctor F G a)
      (fun F G => Iso.refl (StrongTrans.appFunctor F G a))).toPrelaxFunctor.mapFunctor F G =
        StrongTrans.appFunctor F G a :=
  copyHomOfHomFunctors_mapFunctor (evaluationAt (C := B) a).toPseudofunctor
    (fun F G => StrongTrans.appFunctor F G a)
      (fun F G => Iso.refl (StrongTrans.appFunctor F G a)) F G

end PointEvaluation

end CategoryTheory.Pseudofunctor.CopyHomImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.copyHom
#print axioms CategoryTheory.Pseudofunctor.copyHomOfHomFunctors
#print axioms CategoryTheory.Pseudofunctor.copyHomOfHomFunctors_eq_copyHom
