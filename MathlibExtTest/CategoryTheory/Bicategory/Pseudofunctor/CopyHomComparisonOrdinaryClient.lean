/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CopyHom.Comparison

/-!
# Ordinary clients of the complete copied hom comparison

The bicategories have six independent universe levels. The chosen hom Isos,
complete strong-transformation laws, actual chosen inverse, both modification
caps and the original weak unitors are retained. Supplied whole hom functors
are compared through their original reindexing identity, not through newly
assumed equivalences or endpoint equalities.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.CopyHomComparisonOrdinaryClient

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wB vB uB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

section HomObjects

variable (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (φ : ∀ {a b : A} (f : a ⟶ b), m f ≅ F.map f)

example : F ⟶ copyHom F m φ := copyHomStrongTrans F m φ

example (a : A) : (copyHomStrongTrans F m φ).app a = 𝟙 (F.obj a) :=
  copyHomStrongTrans_app F m φ a

example {a b : A} (f : a ⟶ b) :
    (copyHomStrongTrans F m φ).naturality f =
      ρ_ (F.map f) ≪≫ (φ f).symm ≪≫ (λ_ (m f)).symm :=
  copyHomStrongTrans_naturality F m φ f

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (F.map₂ η ▷ 𝟙 (F.obj b)) ≫ ((copyHomStrongTrans F m φ).naturality g).hom =
      ((copyHomStrongTrans F m φ).naturality f).hom ≫
        (𝟙 (F.obj a) ◁ (copyHom F m φ).map₂ η) :=
  (copyHomStrongTrans F m φ).naturality_naturality η

example (a : A) :
    ((copyHomStrongTrans F m φ).naturality (𝟙 a)).hom ≫
        (𝟙 (F.obj a) ◁ ((copyHom F m φ).mapId a).hom) =
      (F.mapId a).hom ▷ 𝟙 (F.obj a) ≫
        (λ_ (𝟙 (F.obj a))).hom ≫ (ρ_ (𝟙 (F.obj a))).inv :=
  (copyHomStrongTrans F m φ).naturality_id a

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((copyHomStrongTrans F m φ).naturality (f ≫ g)).hom ≫
        (𝟙 (F.obj a) ◁ ((copyHom F m φ).mapComp f g).hom) =
      (F.mapComp f g).hom ▷ 𝟙 (F.obj c) ≫
        (α_ (F.map f) (F.map g) (𝟙 (F.obj c))).hom ≫
        (F.map f ◁ ((copyHomStrongTrans F m φ).naturality g).hom) ≫
        (α_ (F.map f) (𝟙 (F.obj b)) (m g)).inv ≫
        (((copyHomStrongTrans F m φ).naturality f).hom ▷ m g) ≫
        (α_ (𝟙 (F.obj a)) (m f) (m g)).hom :=
  (copyHomStrongTrans F m φ).naturality_comp f g

example : Bicategory.Equivalence F (copyHom F m φ) := copyHomEquivalence F m φ

example : (copyHomEquivalence F m φ).hom = copyHomStrongTrans F m φ :=
  copyHomEquivalence_hom F m φ

example (a : A) : (copyHomEquivalence F m φ).hom.app a = 𝟙 (F.obj a) :=
  copyHomEquivalence_hom_app F m φ a

example (a : A) : (copyHomEquivalence F m φ).inv.app a = 𝟙 (F.obj a) :=
  copyHomEquivalence_inv_app F m φ a

end HomObjects

section HomFunctors

variable (F : A ⥤ᵖ B)
  (H : ∀ a b : A, (a ⟶ b) ⥤ (F.obj a ⟶ F.obj b))
  (ι : ∀ a b : A, H a b ≅ F.toPrelaxFunctor.mapFunctor a b)

example : copyHomOfHomFunctors F H ι ≌ F :=
  homComparisonTransportCanonicalEquivalence F H ι

example (a : A) :
    (homComparisonTransportCanonicalEquivalence F H ι).hom.app a = 𝟙 (F.obj a) :=
  homComparisonTransportCanonicalEquivalence_hom_app F H ι a

example (a : A) :
    (homComparisonTransportCanonicalEquivalence F H ι).inv.app a = 𝟙 (F.obj a) :=
  homComparisonTransportCanonicalEquivalence_inv_app F H ι a

example : copyHomOfHomFunctors F H ι ⟶ F := homComparisonTransportStrongTrans F H ι

example : F ⟶ copyHomOfHomFunctors F H ι := homComparisonTransportInverseStrongTrans F H ι

example : copyHomOfHomFunctors F H ι ≌ F := homComparisonTransportEquivalence F H ι

example :
    𝟙 (copyHomOfHomFunctors F H ι) ≅
      homComparisonTransportStrongTrans F H ι ≫
        homComparisonTransportInverseStrongTrans F H ι :=
  homComparisonTransportUnitModificationIso F H ι

example :
    homComparisonTransportInverseStrongTrans F H ι ≫
        homComparisonTransportStrongTrans F H ι ≅ 𝟙 F :=
  homComparisonTransportCounitModificationIso F H ι

example (a : A) :
    (homComparisonTransportUnitModificationIso F H ι).hom.as.app a =
      (λ_ (𝟙 (F.obj a))).inv :=
  homComparisonTransportUnitModificationIso_hom_app F H ι a

example (a : A) :
    (homComparisonTransportUnitModificationIso F H ι).inv.as.app a =
      (λ_ (𝟙 (F.obj a))).hom :=
  homComparisonTransportUnitModificationIso_inv_app F H ι a

example (a : A) :
    (homComparisonTransportCounitModificationIso F H ι).hom.as.app a =
      (λ_ (𝟙 (F.obj a))).hom :=
  homComparisonTransportCounitModificationIso_hom_app F H ι a

example (a : A) :
    (homComparisonTransportCounitModificationIso F H ι).inv.as.app a =
      (λ_ (𝟙 (F.obj a))).inv :=
  homComparisonTransportCounitModificationIso_inv_app F H ι a

example :
    (homComparisonTransportEquivalence F H ι).hom =
      homComparisonTransportStrongTrans F H ι := homComparisonTransportEquivalence_hom F H ι

example :
    (homComparisonTransportEquivalence F H ι).inv =
      homComparisonTransportInverseStrongTrans F H ι :=
  homComparisonTransportEquivalence_inv F H ι

example :
    (homComparisonTransportEquivalence F H ι).unit =
      homComparisonTransportUnitModificationIso F H ι := homComparisonTransportEquivalence_unit F H ι

example :
    (homComparisonTransportEquivalence F H ι).counit =
      Bicategory.adjointifyCounit
        (homComparisonTransportUnitModificationIso F H ι)
        (homComparisonTransportCounitModificationIso F H ι) :=
  homComparisonTransportEquivalence_counit F H ι

example (Q : A ⥤ᵖ B) (Γ : Q ⟶ F) : Q ⟶ copyHomOfHomFunctors F H ι :=
  homComparisonTransportBackStrongTrans F H ι Q Γ

example (Q : A ⥤ᵖ B) (Γ : Q ⟶ F) (a : A) :
    (homComparisonTransportBackStrongTrans F H ι Q Γ).app a = Γ.app a :=
  homComparisonTransportBackStrongTrans_app F H ι Q Γ a

example (Q : A ⥤ᵖ B) (Γ : Q ⟶ F) :
    Γ ≫ homComparisonTransportInverseStrongTrans F H ι ≅
      homComparisonTransportBackStrongTrans F H ι Q Γ :=
  homComparisonTransportBackModificationIso F H ι Q Γ

end HomFunctors

end CategoryTheory.Pseudofunctor.CopyHomComparisonOrdinaryClient

#print axioms CategoryTheory.Pseudofunctor.copyHomStrongTrans
#print axioms CategoryTheory.Pseudofunctor.copyHomEquivalence
#print axioms CategoryTheory.Pseudofunctor.homComparisonTransportEquivalence
#print axioms CategoryTheory.Pseudofunctor.homComparisonTransportBackModificationIso
