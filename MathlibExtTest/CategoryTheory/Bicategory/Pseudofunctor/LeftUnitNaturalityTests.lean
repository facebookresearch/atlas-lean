/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Coherence.LeftUnitNaturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.InverseNaturality

/-!
# Public clients for composition-unit naturality

These clients check the complete forward and inverse modification isomorphisms,
their mapped-identity component, and evaluation of the generic inverse square.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.LeftUnitNaturalityTests

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA wB vA vB uA uB

variable {A : Type uA} [instA : Bicategory.{wA, vA} A]
variable {B : Type uB} [instB : Bicategory.{wB, vB} B]

def fullIso {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (hcomp (𝟙 (Pseudofunctor.id A)) η ≫ compIdCompHom G) ≅
      (compIdCompHom F ≫ η) :=
  leftUnitNaturalityIso η

/-- A public caller receives the complete inverse ModIso at the exact unit endpoints. -/
def fullInverseIso {F G : A ⥤ᵖ B} (η : F ⟶ G) :
    (η ≫ compIdCompInv G) ≅
      (compIdCompInv F ≫ hcomp (𝟙 (Pseudofunctor.id A)) η) :=
  leftUnitInverseNaturalityIso η

theorem hom_app {F G : A ⥤ᵖ B} (η : F ⟶ G) (a : A) :
    (leftUnitNaturalityIso η).hom.as.app a =
      (α_ (F.map (𝟙 a)) (η.app a) (𝟙 (G.obj a))).hom ≫
        F.map (𝟙 a) ◁ (ρ_ (η.app a)).hom ≫ (F.mapId a).hom ▷ η.app a :=
  leftUnitNaturalityIso_hom_app_data η a

section Inverse

variable {P₀ Q₀ P₁ Q₁ : A ⥤ᵖ B}
variable (eX : Bicategory.Equivalence P₀ Q₀)
variable (eY : Bicategory.Equivalence P₁ Q₁)
variable (p : P₀ ⟶ P₁) (q : Q₀ ⟶ Q₁)
variable (n : p ≫ eY.hom ≅ eX.hom ≫ q) (a : A)

def inverseSquare : q ≫ eY.inv ≅ eX.inv ≫ p :=
  Bicategory.SpecifiedEquivalence.inverseNaturalityIso
    eX.toSpecified eY.toSpecified p q n

theorem evaluation :
    HEq
      (modIsoApp
        (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
          eX.toSpecified eY.toSpecified p q n) a)
      (Bicategory.SpecifiedEquivalence.inverseNaturalityIso
        (eX.appEquiv a).toSpecified (eY.appEquiv a).toSpecified
        (p.app a) (q.app a) (modIsoApp n a)) :=
  modIsoApp_inverseNaturalityIso_heq eX eY p q n a

end Inverse

end CategoryTheory.Pseudofunctor.LeftUnitNaturalityTests
