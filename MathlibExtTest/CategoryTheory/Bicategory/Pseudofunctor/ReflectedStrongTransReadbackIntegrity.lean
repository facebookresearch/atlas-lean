/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransformation

/-!
# Integrity of the reflected strong-transformation readbacks

Every exposed image, frame and readback of the reflected
strong-transformation development is pinned here from outside it: each
declaration is stated at its published type, each definition at its
published formula, and the unit, two-cell and composition equations at
their published pastes, with all compositor and unitor caps written out.

The assembled strong transformation is then checked against the ordinary
`Pseudofunctor.StrongTrans` laws at the retained components, so that the
three structure fields and the three reflected equations cannot drift
apart.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.ReflectedStrongTransReadbackIntegrity

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} (Q : B ⥤ᵖ C)
  (hQ : ∀ a b, (Q.toPrelaxFunctor.mapFunctor a b).FullyFaithful)
  (τ : F.comp Q ⟶ G.comp Q)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, Q.map (c a) ≅ τ.app a)

/-! ### The image transformation -/

-- The image transformation is a strong transformation of the composites.
example : F.comp Q ⟶ G.comp Q := reflectionImage Q τ c κ

-- It is the component transport of the given transformation along the forward images.
example : reflectionImage Q τ c κ = StrongTrans.componentTransport τ (fun a => Q.map (c a)) κ :=
  rfl

-- Its components are literally the forward images of the supplied one-cells.
example (a : A) : (reflectionImage Q τ c κ).app a = Q.map (c a) := rfl

/-! ### The lifted naturality square -/

-- The image square has the compositor-capped frame.
example {a b : A} (f : a ⟶ b) : Q.map (F.map f ≫ c b) ≅ Q.map (c a ≫ G.map f) :=
  reflectedNaturalityImage Q τ c κ f

-- Both caps of the image square are the native compositors, in this order.
example {a b : A} (f : a ⟶ b) :
    reflectedNaturalityImage Q τ c κ f =
      Q.mapComp (F.map f) (c b) ≪≫ (reflectionImage Q τ c κ).naturality f ≪≫
        (Q.mapComp (c a) (G.map f)).symm :=
  rfl

-- The lifted square has the source frame.
example {a b : A} (f : a ⟶ b) : F.map f ≫ c b ≅ c a ≫ G.map f :=
  reflectedNaturality Q hQ τ c κ f

-- It is the preimage of the capped image square under the same local Hom functor.
example {a b : A} (f : a ⟶ b) :
    reflectedNaturality Q hQ τ c κ f =
      (hQ (F.obj a) (G.obj b)).preimageIso (reflectedNaturalityImage Q τ c κ f) :=
  rfl

-- The forward direction maps back to the capped image square.
example {a b : A} (f : a ⟶ b) :
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).hom = (reflectedNaturalityImage Q τ c κ f).hom :=
  reflectedNaturality_hom Q hQ τ c κ f

-- The reverse direction maps back to the inverse of that same square.
example {a b : A} (f : a ⟶ b) :
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).inv = (reflectedNaturalityImage Q τ c κ f).inv :=
  reflectedNaturality_inv Q hQ τ c κ f

/-! ### Native boundaries of the image square -/

-- The native square has the uncapped image frame.
example {a b : A} (f : a ⟶ b) :
    Q.map (F.map f) ≫ Q.map (c b) ≅ Q.map (c a) ≫ Q.map (G.map f) :=
  nativeReflectionNaturality Q τ c κ f

-- It is the naturality square of the image transformation itself.
example {a b : A} (f : a ⟶ b) :
    nativeReflectionNaturality Q τ c κ f = (reflectionImage Q τ c κ).naturality f :=
  rfl

-- The forward lift is the three-map word: compositor, native square, inverse compositor.
example {a b : A} (f : a ⟶ b) :
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).hom =
      (Q.mapComp (F.map f) (c b)).hom ≫ (nativeReflectionNaturality Q τ c κ f).hom ≫
        (Q.mapComp (c a) (G.map f)).inv :=
  nativeReflectionNaturality_image Q hQ τ c κ f

-- The native square is natural on an arbitrary, possibly noninvertible two-cell.
example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    Q.map₂ (F.map₂ η) ▷ Q.map (c b) ≫ (nativeReflectionNaturality Q τ c κ g).hom =
      (nativeReflectionNaturality Q τ c κ f).hom ≫ Q.map (c a) ◁ Q.map₂ (G.map₂ η) :=
  nativeReflectionNaturality_twoCell Q τ c κ η

-- The native unit equation keeps both identity constraints beside the mapped unitors.
example (a : A) :
    (nativeReflectionNaturality Q τ c κ (𝟙 a)).hom ≫
        Q.map (c a) ◁ (Q.map₂ (G.mapId a).hom ≫ (Q.mapId (G.obj a)).hom) =
      (Q.map₂ (F.mapId a).hom ≫ (Q.mapId (F.obj a)).hom) ▷ Q.map (c a) ≫
        (λ_ (Q.map (c a))).hom ≫ (ρ_ (Q.map (c a))).inv :=
  nativeReflectionNaturality_identity Q τ c κ a

-- The native composition equation keeps every compositor cap on both sides.
example {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (nativeReflectionNaturality Q τ c κ (f ≫ g)).hom ≫
        Q.map (c a) ◁ (Q.map₂ (G.mapComp f g).hom ≫ (Q.mapComp (G.map f) (G.map g)).hom) =
      (Q.map₂ (F.mapComp f g).hom ≫ (Q.mapComp (F.map f) (F.map g)).hom) ▷ Q.map (c d) ≫
        (α_ _ _ _).hom ≫ Q.map (F.map f) ◁ (nativeReflectionNaturality Q τ c κ g).hom ≫
          (α_ _ _ _).inv ≫ (nativeReflectionNaturality Q τ c κ f).hom ▷ Q.map (G.map g) ≫
            (α_ _ _ _).hom :=
  nativeReflectionNaturality_composition Q τ c κ f g

/-! ### The postcomposition readback -/

-- The postcomposition square has the uncapped image frame as well.
example {a b : A} (f : a ⟶ b) :
    Q.map (F.map f) ≫ Q.map (c b) ≅ Q.map (c a) ≫ Q.map (G.map f) :=
  reflectedPostcompNaturality Q hQ τ c κ f

-- It is the lifted square between the inverse and forward compositors.
example {a b : A} (f : a ⟶ b) :
    reflectedPostcompNaturality Q hQ τ c κ f =
      (Q.mapComp (F.map f) (c b)).symm ≪≫ Q.map₂Iso (reflectedNaturality Q hQ τ c κ f) ≪≫
        Q.mapComp (c a) (G.map f) :=
  rfl

-- Both compositor triangles recover the naturality square of the image transformation.
example {a b : A} (f : a ⟶ b) :
    reflectedPostcompNaturality Q hQ τ c κ f = (reflectionImage Q τ c κ).naturality f :=
  reflectedPostcompNaturality_readback Q hQ τ c κ f

-- Equivalently, the readback lands on the native square.
example {a b : A} (f : a ⟶ b) :
    reflectedPostcompNaturality Q hQ τ c κ f = nativeReflectionNaturality Q τ c κ f :=
  reflectedPostcompNaturality_readback Q hQ τ c κ f

/-! ### The three reflected laws -/

-- Two-cell naturality of the lifted squares.
example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ c b ≫ (reflectedNaturality Q hQ τ c κ g).hom =
      (reflectedNaturality Q hQ τ c κ f).hom ≫ c a ◁ G.map₂ η :=
  reflectedNaturality_twoCell Q hQ τ c κ η

-- The unit equation at the retained components, with both unitors.
example (a : A) :
    (reflectedNaturality Q hQ τ c κ (𝟙 a)).hom ≫ c a ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ c a ≫ (λ_ (c a)).hom ≫ (ρ_ (c a)).inv :=
  reflectedNaturality_identity Q hQ τ c κ a

-- The composition equation at the retained components, with all three associators.
example {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (reflectedNaturality Q hQ τ c κ (f ≫ g)).hom ≫ c a ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ c d ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (reflectedNaturality Q hQ τ c κ g).hom ≫
          (α_ _ _ _).inv ≫ (reflectedNaturality Q hQ τ c κ f).hom ▷ G.map g ≫
            (α_ _ _ _).hom :=
  reflectedNaturality_composition Q hQ τ c κ f g

/-! ### The assembled strong transformation -/

-- The assembled transformation goes between the original pseudofunctors.
example : F ⟶ G := reflectStrong Q hQ τ c κ

-- Its component function is the supplied one.
example : (reflectStrong Q hQ τ c κ).app = c := rfl

-- Each component is the supplied one-cell.
example (a : A) : (reflectStrong Q hQ τ c κ).app a = c a :=
  reflectStrong_component Q hQ τ c κ a

-- Its naturality is the lifted square.
example {a b : A} (f : a ⟶ b) :
    (reflectStrong Q hQ τ c κ).naturality f = reflectedNaturality Q hQ τ c κ f :=
  reflectStrong_naturality Q hQ τ c κ f

-- Its structural two-cell law is the reflected one at the retained components.
example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ c b ≫ ((reflectStrong Q hQ τ c κ).naturality g).hom =
      ((reflectStrong Q hQ τ c κ).naturality f).hom ≫ c a ◁ G.map₂ η :=
  (reflectStrong Q hQ τ c κ).naturality_naturality η

-- Its structural unit law is the reflected unit equation.
example (a : A) :
    ((reflectStrong Q hQ τ c κ).naturality (𝟙 a)).hom ≫ c a ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ c a ≫ (λ_ (c a)).hom ≫ (ρ_ (c a)).inv :=
  (reflectStrong Q hQ τ c κ).naturality_id a

-- Its structural composition law is the reflected composition equation.
example {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    ((reflectStrong Q hQ τ c κ).naturality (f ≫ g)).hom ≫ c a ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ c d ≫ (α_ _ _ _).hom ≫
        F.map f ◁ ((reflectStrong Q hQ τ c κ).naturality g).hom ≫
          (α_ _ _ _).inv ≫ ((reflectStrong Q hQ τ c κ).naturality f).hom ▷ G.map g ≫
            (α_ _ _ _).hom :=
  (reflectStrong Q hQ τ c κ).naturality_comp f g

end CategoryTheory.Pseudofunctor.ReflectedStrongTransReadbackIntegrity

#print axioms CategoryTheory.Pseudofunctor.reflectionImage
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturalityImage
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturality
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturality_hom
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturality_inv
#print axioms CategoryTheory.Pseudofunctor.reflectedPostcompNaturality
#print axioms CategoryTheory.Pseudofunctor.reflectedPostcompNaturality_readback
#print axioms CategoryTheory.Pseudofunctor.nativeReflectionNaturality
#print axioms CategoryTheory.Pseudofunctor.nativeReflectionNaturality_image
#print axioms CategoryTheory.Pseudofunctor.nativeReflectionNaturality_twoCell
#print axioms CategoryTheory.Pseudofunctor.nativeReflectionNaturality_identity
#print axioms CategoryTheory.Pseudofunctor.nativeReflectionNaturality_composition
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturality_twoCell
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturality_identity
#print axioms CategoryTheory.Pseudofunctor.reflectedNaturality_composition
#print axioms CategoryTheory.Pseudofunctor.reflectStrong
#print axioms CategoryTheory.Pseudofunctor.reflectStrong_component
#print axioms CategoryTheory.Pseudofunctor.reflectStrong_naturality

end
