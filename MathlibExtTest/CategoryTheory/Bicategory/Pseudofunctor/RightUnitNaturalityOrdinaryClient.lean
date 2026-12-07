/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.RightUnitNaturality

/-!
# Ordinary clients of whole right-unit and inverse naturality

The two bicategories have independent object, one-cell and two-cell universes.
The complete forward and inverse modification Isos retain the actual unit
comparisons, adjusted counits, endpoint transports and weak unitors. Pointwise
inverse naturality uses the actual appEquiv and evaluated forward square.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.RightUnitNaturalityOrdinaryClient

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

local instance nativeStrongTransCategory {F G : A ⥤ᵖ B} :
    Category (StrongTrans F G) := StrongTrans.homCategory

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    hcomp η (𝟙 (Pseudofunctor.id B)) ≫ compCompIdHom G ≅
      compCompIdHom F ≫ η := rightUnitNaturalityIso η

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    η ≫ compCompIdInv G ≅
      compCompIdInv F ≫ hcomp η (𝟙 (Pseudofunctor.id B)) :=
  rightUnitInverseNaturalityIso η

example {F G : A ⥤ᵖ B} (η : F ⟶ G) (a : A) :
    HEq ((rightUnitNaturalityIso η).hom.as.app a)
      ((ρ_ (η.app a ≫ 𝟙 (G.obj a))).hom ≫
        (ρ_ (η.app a)).hom ≫ (λ_ (η.app a)).inv) :=
  rightUnitNaturalityIso_hom_app η a

example {F G : A ⥤ᵖ B} (η : F ⟶ G) (a : A) :
    modIsoApp (rightUnitInverseNaturalityIso η) a =
      (λ_ (η.app a ≫ 𝟙 (G.obj a))).symm :=
  rightUnitInverseNaturalityIso_app η a

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (rightUnitNaturalityIso η).hom ≫ (rightUnitNaturalityIso η).inv =
      𝟙 (hcomp η (𝟙 (Pseudofunctor.id B)) ≫ compCompIdHom G) :=
  Iso.hom_inv_id _

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (rightUnitNaturalityIso η).inv ≫ (rightUnitNaturalityIso η).hom =
      𝟙 (compCompIdHom F ≫ η) := Iso.inv_hom_id _

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (rightUnitInverseNaturalityIso η).hom ≫ (rightUnitInverseNaturalityIso η).inv =
      𝟙 (η ≫ compCompIdInv G) := Iso.hom_inv_id _

example {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (rightUnitInverseNaturalityIso η).inv ≫ (rightUnitInverseNaturalityIso η).hom =
      𝟙 (compCompIdInv F ≫ hcomp η (𝟙 (Pseudofunctor.id B))) :=
  Iso.inv_hom_id _

example {P₀ Q₀ P₁ Q₁ : A ⥤ᵖ B}
    (eX : Bicategory.Equivalence P₀ Q₀) (eY : Bicategory.Equivalence P₁ Q₁)
    (p : P₀ ⟶ P₁) (q : Q₀ ⟶ Q₁)
    (n : p ≫ eY.hom ≅ eX.hom ≫ q) (a : A) :
    HEq
      (modIsoApp
        (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
          eX.toSpecified eY.toSpecified p q n) a)
      (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
        (eX.appEquiv a).toSpecified (eY.appEquiv a).toSpecified
        (p.app a) (q.app a) (modIsoApp n a)) :=
  modIsoApp_inverseNaturalityIso_heq eX eY p q n a

end CategoryTheory.Pseudofunctor.RightUnitNaturalityOrdinaryClient

#print axioms CategoryTheory.Pseudofunctor.modIsoApp_inverseNaturalityIso_heq
#print axioms CategoryTheory.Pseudofunctor.rightUnitNaturalityIso
#print axioms CategoryTheory.Pseudofunctor.rightUnitInverseNaturalityIso
#print axioms CategoryTheory.Pseudofunctor.rightUnitInverseNaturalityIso_app
