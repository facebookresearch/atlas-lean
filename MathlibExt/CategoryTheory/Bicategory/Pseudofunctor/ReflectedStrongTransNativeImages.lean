/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransComponents

/-!
# Literal native boundaries of the SAME actual image transformation

The composite pseudofunctor dictionaries are read through their original
native object, one-cell and two-cell maps. Every image square and all
three strong-transformation laws retain those exact complete boundaries.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} (Q : B ⥤ᵖ C)
  (hQ : ∀ a b, (Q.toPrelaxFunctor.mapFunctor a b).FullyFaithful)
  (τ : F.comp Q ⟶ G.comp Q)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, Q.map (c a) ≅ τ.app a)

/-- The SAME image Iso has literal native input/output boundaries. -/
def nativeReflectionNaturality {a b : A} (f : a ⟶ b) :
    Q.map (F.map f) ≫ Q.map (c b) ≅ Q.map (c a) ≫ Q.map (G.map f) :=
  (reflectionImage Q τ c κ).naturality f

/-- The SAME reflected square has precisely this native three-map image word. -/
theorem nativeReflectionNaturality_image {a b : A} (f : a ⟶ b) :
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).hom =
      (Q.mapComp (F.map f) (c b)).hom ≫ (nativeReflectionNaturality Q τ c κ f).hom ≫
        (Q.mapComp (c a) (G.map f)).inv := reflectedNaturality_hom Q hQ τ c κ f

/-- The actual image square is natural on every supplied noninvertible native two-cell. -/
theorem nativeReflectionNaturality_twoCell {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    Q.map₂ (F.map₂ η) ▷ Q.map (c b) ≫ (nativeReflectionNaturality Q τ c κ g).hom =
      (nativeReflectionNaturality Q τ c κ f).hom ≫ Q.map (c a) ◁ Q.map₂ (G.map₂ η) :=
  (reflectionImage Q τ c κ).naturality_naturality η

/-- The SAME native image unit retains both chronological original identity constraints. -/
theorem nativeReflectionNaturality_identity (a : A) :
    (nativeReflectionNaturality Q τ c κ (𝟙 a)).hom ≫
      Q.map (c a) ◁ (Q.map₂ (G.mapId a).hom ≫ (Q.mapId (G.obj a)).hom) =
    (Q.map₂ (F.mapId a).hom ≫ (Q.mapId (F.obj a)).hom) ▷ Q.map (c a) ≫
      (λ_ (Q.map (c a))).hom ≫ (ρ_ (Q.map (c a))).inv :=
  (reflectionImage Q τ c κ).naturality_id a

/-- The actual full native composition law keeps every original compositor and both side squares. -/
theorem nativeReflectionNaturality_composition {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (nativeReflectionNaturality Q τ c κ (f ≫ g)).hom ≫
      Q.map (c a) ◁ (Q.map₂ (G.mapComp f g).hom ≫ (Q.mapComp (G.map f) (G.map g)).hom) =
    (Q.map₂ (F.mapComp f g).hom ≫ (Q.mapComp (F.map f) (F.map g)).hom) ▷ Q.map (c d) ≫
      (α_ _ _ _).hom ≫ Q.map (F.map f) ◁ (nativeReflectionNaturality Q τ c κ g).hom ≫
        (α_ _ _ _).inv ≫ (nativeReflectionNaturality Q τ c κ f).hom ▷ Q.map (G.map g) ≫
          (α_ _ _ _).hom :=
  (reflectionImage Q τ c κ).naturality_comp f g

end CategoryTheory.Pseudofunctor
