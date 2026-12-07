/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CopyHom
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EvaluationAtEval

/-!
# Copied hom objects and fixed-object evaluation

Imported clients use arbitrary bicategories at six independent universe levels.
The chosen hom comparisons, original unit/compositor Isos, and weak target
unitors are retained. The fixed section of binary evaluation is compared with
point evaluation through its actual mapped identity and `copyHom`.
-/

namespace CategoryTheory.Pseudofunctor.CopyHomEvaluationRegression

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

noncomputable section

section CopyHom

variable (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (φ : ∀ {a b : A} (f : a ⟶ b), m f ≅ F.map f)

example : A ⥤ᵖ B := copyHom F m φ

example (a : A) : (copyHom F m φ).obj a = F.obj a := by simp

example {a b : A} (f : a ⟶ b) : (copyHom F m φ).map f = m f := by simp

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (copyHom F m φ).map₂ η = (φ f).hom ≫ F.map₂ η ≫ (φ g).inv := by
  simp only [copyHom_map₂]
  rfl

example (a : A) :
    (copyHom F m φ).mapId a = φ (𝟙 a) ≪≫ F.mapId a := by
  simp only [copyHom_mapId]
  rfl

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (copyHom F m φ).mapComp f g =
      φ (f ≫ g) ≪≫ F.mapComp f g ≪≫
        (whiskerRightIso (φ f).symm (F.map g) ≪≫
          whiskerLeftIso (m f) (φ g).symm) := by
  simp only [copyHom_mapComp]
  rfl

example (a b : A) :
    F.toPrelaxFunctor.mapFunctor a b ≅
      (copyHom F m φ).toPrelaxFunctor.mapFunctor a b :=
  copyHomMapFunctorIso F m φ a b

example (a b : A) (f : a ⟶ b) :
    (copyHomMapFunctorIso F m φ a b).hom.app f = (φ f).inv := by
  simp only [copyHomMapFunctorIso_hom_app]
  rfl

example (a b : A) (f : a ⟶ b) :
    (copyHomMapFunctorIso F m φ a b).inv.app f = (φ f).hom := by
  simp only [copyHomMapFunctorIso_inv_app]
  rfl

-- Conjugation cancels the middle chosen comparison when composing two cells.
example {a b : A} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (copyHom F m φ).map₂ η ≫ (copyHom F m φ).map₂ θ =
      (φ f).hom ≫ F.map₂ (η ≫ θ) ≫ (φ h).inv := by
  exact Eq.trans ((copyHom F m φ).map₂_comp η θ).symm (copyHom_map₂ F m φ (η ≫ θ))

-- A genuinely padded one-cell choice requires only the weak target's left unitor.
example : A ⥤ᵖ B :=
  copyHom F (fun {a _} f => 𝟙 (F.obj a) ≫ F.map f) (fun f => λ_ (F.map f))

example (a : A) :
    (copyHom F (fun {a _} f => 𝟙 (F.obj a) ≫ F.map f)
      (fun f => λ_ (F.map f))).mapId a =
        λ_ (F.map (𝟙 a)) ≪≫ F.mapId a := by
  simp only [copyHom_mapId]
  rfl

end CopyHom

section Evaluation

variable (a : A)

example : StrictPseudofunctor (A ⥤ᵖ B) B := evaluationAt a

example (F : A ⥤ᵖ B) : (evaluationAt a).obj F = F.obj a := by simp

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (evaluationAt a).map η = η.app a := by simp

example {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (Γ : η ⟶ θ) :
    (evaluationAt a).map₂ Γ = Γ.as.app a := by
  simp only [evaluationAt_map₂]
  rfl

example (F : A ⥤ᵖ B) :
    (evaluationAt a).mapId F = Iso.refl (𝟙 (F.obj a)) := by
  simp only [evaluationAt_mapId]
  rfl

example {F G H : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ H) :
    (evaluationAt a).mapComp η θ = Iso.refl (η.app a ≫ θ.app a) := by
  simp only [evaluationAt_mapComp]
  rfl

example (F G : A ⥤ᵖ B) :
    (evaluationAt a).toPseudofunctor.toPrelaxFunctor.mapFunctor F G =
      StrongTrans.appFunctor F G a := evaluationAt_mapFunctor a F G

example {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (e : η ≅ θ) :
    (evaluationAt a).toPseudofunctor.map₂Iso e = modIsoApp e a :=
  evaluationAt_map₂Iso a e

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (fixedEvaluation a).map η = η.app a ≫ G.map (𝟙 a) := fixedEvaluation_map a η

example (F : A ⥤ᵖ B) :
    (fixedEvaluation a).mapId F = evalMapId (F, a) := fixedEvaluation_mapId a F

-- The section's left unitor remains part of the original binary compositor.
example {F G H : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ H) :
    (fixedEvaluation a).mapComp η θ =
      whiskerLeftIso (η.app a ≫ θ.app a) (H.map₂Iso (λ_ (𝟙 a)).symm) ≪≫
        evalMapComp ((η, 𝟙 a) : (F, a) ⟶ (G, a)) ((θ, 𝟙 a) : (G, a) ⟶ (H, a)) :=
  fixedEvaluation_mapComp a η θ

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    evaluationAtEvalMapIso a η =
      whiskerLeftIso (η.app a) (G.mapId a) ≪≫ ρ_ (η.app a) := rfl

example {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (Γ : η ⟶ θ) :
    (normalizedFixedEvaluation a).map₂ Γ = Γ.as.app a :=
  normalizedFixedEvaluation_map₂ a Γ

example (F : A ⥤ᵖ B) :
    (normalizedFixedEvaluation a).mapId F = Iso.refl (𝟙 (F.obj a)) :=
  normalizedFixedEvaluation_mapId a F

example {F G H : A ⥤ᵖ B} (η : F ⟶ G) (θ : G ⟶ H) :
    (normalizedFixedEvaluation a).mapComp η θ = Iso.refl (η.app a ≫ θ.app a) :=
  normalizedFixedEvaluation_mapComp a η θ

-- This compares the complete pseudofunctors, including both comparison Isos.
example :
    (evaluationAt (C := B) a).toPseudofunctor =
      copyHom (fixedEvaluation a) (fun η => η.app a)
        (fun η => (evaluationAtEvalMapIso a η).symm) :=
  evaluationAt_toPseudofunctor_eq_normalizedFixedEvaluation a

end Evaluation

end

end CategoryTheory.Pseudofunctor.CopyHomEvaluationRegression
