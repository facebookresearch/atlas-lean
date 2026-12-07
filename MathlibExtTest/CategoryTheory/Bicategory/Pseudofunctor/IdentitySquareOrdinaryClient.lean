/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.IdentitySquare

/-!
# Ordinary clients of the complete mapped identity square

Source and target bicategories have independent object, one-cell and two-cell
universes. Both original mapId caps and both mapComp comparisons remain in the
full Iso equality. The forward and inverse clients project that same equality,
without choosing an inverse image or imposing strict unit laws.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.IdentitySquareOrdinaryClient

open Category Bicategory

universe wA vA uA wC vC uC

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {C : Type uC} [Bicategory.{wC, vC} C]

example (K : A ⥤ᵖ C) {X Y : A} {s t : X ⟶ Y} (k : s ≅ t) :
    whiskerLeftIso (K.map s) (K.mapId Y).symm ≪≫
        ((K.mapComp s (𝟙 Y)).symm ≪≫
          K.map₂Iso (ρ_ s ≪≫ k ≪≫ (λ_ t).symm) ≪≫ K.mapComp (𝟙 X) t) ≪≫
        whiskerRightIso (K.mapId X) (K.map t) =
      ρ_ (K.map s) ≪≫ K.map₂Iso k ≪≫ (λ_ (K.map t)).symm :=
  mappedIdentitySquare K k

example (K : A ⥤ᵖ C) {X Y : A} {s t : X ⟶ Y} (k : s ≅ t) :
    (whiskerLeftIso (K.map s) (K.mapId Y).symm ≪≫
        ((K.mapComp s (𝟙 Y)).symm ≪≫
          K.map₂Iso (ρ_ s ≪≫ k ≪≫ (λ_ t).symm) ≪≫ K.mapComp (𝟙 X) t) ≪≫
        whiskerRightIso (K.mapId X) (K.map t)).hom =
      (ρ_ (K.map s) ≪≫ K.map₂Iso k ≪≫ (λ_ (K.map t)).symm).hom :=
  congrArg Iso.hom (mappedIdentitySquare K k)

example (K : A ⥤ᵖ C) {X Y : A} {s t : X ⟶ Y} (k : s ≅ t) :
    (whiskerLeftIso (K.map s) (K.mapId Y).symm ≪≫
        ((K.mapComp s (𝟙 Y)).symm ≪≫
          K.map₂Iso (ρ_ s ≪≫ k ≪≫ (λ_ t).symm) ≪≫ K.mapComp (𝟙 X) t) ≪≫
        whiskerRightIso (K.mapId X) (K.map t)).inv =
      (ρ_ (K.map s) ≪≫ K.map₂Iso k ≪≫ (λ_ (K.map t)).symm).inv :=
  congrArg Iso.inv (mappedIdentitySquare K k)

example (K : A ⥤ᵖ C) {X Y : A} (s : X ⟶ Y) :
    whiskerLeftIso (K.map s) (K.mapId Y).symm ≪≫
        ((K.mapComp s (𝟙 Y)).symm ≪≫
          K.map₂Iso (ρ_ s ≪≫ Iso.refl s ≪≫ (λ_ s).symm) ≪≫
          K.mapComp (𝟙 X) s) ≪≫ whiskerRightIso (K.mapId X) (K.map s) =
      ρ_ (K.map s) ≪≫ K.map₂Iso (Iso.refl s) ≪≫ (λ_ (K.map s)).symm :=
  mappedIdentitySquare K (Iso.refl s)

end CategoryTheory.Pseudofunctor.IdentitySquareOrdinaryClient

#print axioms CategoryTheory.Pseudofunctor.mappedIdentitySquare
