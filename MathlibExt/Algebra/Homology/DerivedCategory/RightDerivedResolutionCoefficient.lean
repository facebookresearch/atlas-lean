/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomotopyCoefficient
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleComparison
import Mathlib.Tactic

/-!
# Ordinary right-derived coefficients on the original extended resolution

The native ordinary right-derived transformation is read on the same
chosen injective resolution used by the original natural-to-integer
comparison. Coefficient naturality of extension by zero and the original
homology comparison prove the exact coefficient square in every ordinary
degree. No resolution comparison or right-derived coefficient square is
assumed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits ComplexShape

namespace CategoryTheory.Functor.RightDerivedFunctorPlusSingle

universe uC vC wC uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The coefficient transformation on the original extended resolution
is the native homotopy coefficient map followed by original homology. -/
def resolutionHomologyCoefficient (n : ℤ) :
    resH ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n ⟶
      resH ⋙ G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n :=
  Functor.whiskerLeft resH
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) n))

/-- The original ordinary right-derived resolution comparison sends
the native right-derived coefficient map to the original extended-resolution map. -/
@[reassoc]
theorem rightDerivedIsoRes_coefficient_app (X : C) (n : ℕ) :
    (NatTrans.rightDerived α n).app X ≫ (rightDerivedIsoRes G n).hom.app X =
      (rightDerivedIsoRes F n).hom.app X ≫
        (resolutionHomologyCoefficient α (n : ℤ)).app X := by
  let P := (injectiveResolutions C).obj X
  let A := (NatTrans.mapHomotopyCategory α (ComplexShape.up ℕ)).app P
  let Hℕ := HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n
  let Hℤ := HomotopyCategory.homologyFunctor D (ComplexShape.up ℤ) (n : ℤ)
  let eH := HomotopyCategory.extendHomologyFunctorIso (C := D)
    embeddingUpNat n (n : ℤ) rfl
  have h₁ : Hℕ.map A ≫ eH.inv.app ((G.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) =
      eH.inv.app ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
        Hℤ.map ((embeddingUpNat.extendHomotopyFunctor D).map A) :=
    eH.inv.naturality A
  have h₂ : Hℤ.map ((embeddingUpNat.extendHomotopyFunctor D).map A) ≫
        Hℤ.map ((G.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P) =
      Hℤ.map ((F.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P) ≫
        Hℤ.map ((NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)).app
          ((embeddingUpNat.extendHomotopyFunctor C).obj P)) := by
    simpa only [Functor.map_comp] using
      congrArg Hℤ.map (Functor.mapHomotopyCategoryExtendIso_coefficient α embeddingUpNat P)
  change Hℕ.map A ≫
      (eH.inv.app ((G.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
        Hℤ.map ((G.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P)) =
    (eH.inv.app ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
      Hℤ.map ((F.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P)) ≫
        Hℤ.map ((NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)).app
          ((embeddingUpNat.extendHomotopyFunctor C).obj P))
  calc
    Hℕ.map A ≫
        (eH.inv.app ((G.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
          Hℤ.map ((G.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P)) =
      (eH.inv.app ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
        Hℤ.map ((embeddingUpNat.extendHomotopyFunctor D).map A)) ≫
          Hℤ.map ((G.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P) := by
            rw [← Category.assoc, h₁]
    _ = eH.inv.app ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
        (Hℤ.map ((F.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P) ≫
          Hℤ.map ((NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)).app
            ((embeddingUpNat.extendHomotopyFunctor C).obj P))) := by
            rw [Category.assoc, h₂]
    _ = (eH.inv.app ((F.mapHomotopyCategory (ComplexShape.up ℕ)).obj P) ≫
        Hℤ.map ((F.mapHomotopyCategoryExtendIso embeddingUpNat).hom.app P)) ≫
          Hℤ.map ((NatTrans.mapHomotopyCategory α (ComplexShape.up ℤ)).app
            ((embeddingUpNat.extendHomotopyFunctor C).obj P)) :=
      (Category.assoc _ _ _).symm

/-- The original ordinary right-derived comparison is natural in
coefficient transformations at the functor level. -/
@[reassoc]
theorem rightDerivedIsoRes_coefficient (n : ℕ) :
    NatTrans.rightDerived α n ≫ (rightDerivedIsoRes G n).hom =
      (rightDerivedIsoRes F n).hom ≫ resolutionHomologyCoefficient α (n : ℤ) := by
  apply NatTrans.ext
  funext X
  exact rightDerivedIsoRes_coefficient_app α X n

/-- The inverse original ordinary comparison preserves the same native
right-derived coefficient transformation. -/
@[reassoc]
theorem rightDerivedIsoRes_inv_coefficient_app (X : C) (n : ℕ) :
    (rightDerivedIsoRes F n).inv.app X ≫ (NatTrans.rightDerived α n).app X =
      (resolutionHomologyCoefficient α (n : ℤ)).app X ≫
        (rightDerivedIsoRes G n).inv.app X := by
  apply (cancel_mono ((rightDerivedIsoRes G n).hom.app X)).1
  simp only [Category.assoc, rightDerivedIsoRes_coefficient_app,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]

end CategoryTheory.Functor.RightDerivedFunctorPlusSingle
