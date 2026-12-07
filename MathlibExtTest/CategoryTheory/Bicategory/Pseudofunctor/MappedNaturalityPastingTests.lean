/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.MappedNaturalityPasting

/-!
# Clients of framed and mapped naturality pasting

These examples use the public mapped-naturality API through one ordinary
import. Source, intermediate and target bicategories have independent
object, one-cell and two-cell universes. Component comparisons need not be
reflexive; the source squares, compositor maps and their inverse directions
are kept in the stated equations.
-/

namespace CategoryTheory.MappedNaturalityPastingTests

open Category Bicategory Pseudofunctor Pseudofunctor.StrongTrans
open scoped Pseudofunctor.StrongTrans

universe wC vC uC wD vD uD wE vE uE

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E]
  {P Q R : C ⥤ᵖ D}

example (τ : P ⟶ Q) {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    {p : P.obj X ⟶ P.obj Y} {q : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (T : q ≅ Q.map u) :
    sourceSquareIso τ u K L S T =
      (whiskerRightIso S cY ≪≫ whiskerLeftIso (P.map u) L) ≪≫ τ.naturality u ≪≫
        (whiskerRightIso K q ≪≫ whiskerLeftIso (τ.app X) T).symm :=
  sourceSquareIso_endpointPasting τ u K L S T

example (τ : P ⟶ Q) (X : C)
    {c : P.obj X ⟶ Q.obj X} (K : c ≅ τ.app X) :
    (sourceSquareIso τ (𝟙 X) K K (Iso.refl (P.map (𝟙 X)))
      (Iso.refl (Q.map (𝟙 X)))).hom ≫ c ◁ (Q.mapId X).hom =
      (P.mapId X).hom ▷ c ≫ (λ_ c).hom ≫ (ρ_ c).inv :=
  sourceSquareIso_componentIdentity τ X K

example (τ : P ⟶ Q) {X Y : C} {u v : X ⟶ Y} (Γ : u ⟶ v)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    {p p' : P.obj X ⟶ P.obj Y} {q q' : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (S' : p' ≅ P.map v)
    (T : q ≅ Q.map u) (T' : q' ≅ Q.map v) :
    (S.hom ≫ P.map₂ Γ ≫ S'.inv) ▷ cY ≫ (sourceSquareIso τ v K L S' T').hom =
      (sourceSquareIso τ u K L S T).hom ≫ cX ◁ (T.hom ≫ Q.map₂ Γ ≫ T'.inv) :=
  sourceSquareIso_naturality τ Γ K L S S' T T'

example {τ σ : P ⟶ Q} (Γ : τ ⟶ σ) {X Y : C} (u : X ⟶ Y)
    {cX : P.obj X ⟶ Q.obj X} {cY : P.obj Y ⟶ Q.obj Y}
    {dX : P.obj X ⟶ Q.obj X} {dY : P.obj Y ⟶ Q.obj Y}
    (K : cX ≅ τ.app X) (L : cY ≅ τ.app Y)
    (K' : dX ≅ σ.app X) (L' : dY ≅ σ.app Y)
    {p : P.obj X ⟶ P.obj Y} {q : Q.obj X ⟶ Q.obj Y}
    (S : p ≅ P.map u) (T : q ≅ Q.map u) :
    p ◁ (L.hom ≫ Γ.as.app Y ≫ L'.inv) ≫ (sourceSquareIso σ u K' L' S T).hom =
      (sourceSquareIso τ u K L S T).hom ≫ (K.hom ≫ Γ.as.app X ≫ K'.inv) ▷ q :=
  sourceSquareIso_modification Γ u K L K' L' S T

example (η : P ⟶ Q) (θ : Q ⟶ R) {X Y : C} (u : X ⟶ Y) :
    (η ≫ θ).naturality u =
      twoFactorNaturalityIso (η.naturality u) (θ.naturality u) :=
  vcomp_naturality_iso η θ u

example (F : D ⥤ᵖ E) (τ : P.comp F ⟶ Q.comp F)
    (σ : Q.comp F ⟶ R.comp F) {X : C}
    (c : P.obj X ⟶ Q.obj X) (d : Q.obj X ⟶ R.obj X)
    (K : F.map c ≅ τ.app X) (L : F.map d ≅ σ.app X) :
    mappedCompositeComponent F τ σ c d K L =
      F.mapComp c d ≪≫ twoFactorComparisonIso K L :=
  rfl

example (F : D ⥤ᵖ E) (τ : P.comp F ⟶ Q.comp F)
    (σ : Q.comp F ⟶ R.comp F) {X Y : C} (u : X ⟶ Y)
    (cX : P.obj X ⟶ Q.obj X) (cY : P.obj Y ⟶ Q.obj Y)
    (dX : Q.obj X ⟶ R.obj X) (dY : Q.obj Y ⟶ R.obj Y)
    (K : F.map cX ≅ τ.app X) (K' : F.map cY ≅ τ.app Y)
    (L : F.map dX ≅ σ.app X) (L' : F.map dY ≅ σ.app Y)
    (n : P.map u ≫ cY ≅ cX ≫ Q.map u)
    (m : Q.map u ≫ dY ≅ dX ≫ R.map u)
    (hn : F.mapSquare n =
      sourceSquareIso τ u K K' (Iso.refl (F.map (P.map u)))
        (Iso.refl (F.map (Q.map u))))
    (hm : F.mapSquare m =
      sourceSquareIso σ u L L' (Iso.refl (F.map (Q.map u)))
        (Iso.refl (F.map (R.map u)))) :
    F.map₂Iso (twoFactorNaturalityIso n m) =
      F.mapComp (P.map u) (cY ≫ dY) ≪≫
        sourceSquareIso (τ ≫ σ) u
          (mappedCompositeComponent F τ σ cX dX K L)
          (mappedCompositeComponent F τ σ cY dY K' L')
          (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (R.map u))) ≪≫
        (F.mapComp (cX ≫ dX) (R.map u)).symm :=
  mapped_composite_naturality F τ σ u cX cY dX dY K K' L L' n m hn hm

example {a b c : E} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (ep : p = p') (eq : q = q') :
    eqToIso (congrArg₂ (fun f g => f ≫ g) ep eq) =
      twoFactorComparisonIso (eqToIso ep) (eqToIso eq) :=
  componentPair_eqToIso ep eq

example {a b c : E} {p p' p'' : a ⟶ b} {q q' q'' : b ⟶ c}
    (K : p ≅ p') (L : q ≅ q') (ep : p'' = p') (eq : q'' = q') :
    twoFactorComparisonIso (K ≪≫ (eqToIso ep).symm) (L ≪≫ (eqToIso eq).symm) ≪≫
        eqToIso (congrArg₂ (fun f g => f ≫ g) ep eq) =
      twoFactorComparisonIso K L :=
  componentPair_retyping K L ep eq

#check mapped_sourceSquare_naturality
#check mapped_sourceSquare_identity
#check mapped_sourceSquare_composition
#check mapped_sourceSquare_modification
#check mapped_identity_naturality

end CategoryTheory.MappedNaturalityPastingTests
