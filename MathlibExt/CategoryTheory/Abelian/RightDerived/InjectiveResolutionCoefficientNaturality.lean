/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Coefficient naturality of a supplied injective-resolution reader

The native reader of \(R^nF(X)\) on a supplied injective resolution \(I\)
commutes with every additive coefficient transformation \(\alpha:F\to G\).
The map on the original resolution complex is the native coefficient map,
and the proof uses its existing homotopy-category reader. The resolution
and cohomology model are constructed by Mathlib, not supplied as an Iso.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.InjectiveResolution

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  {X : C} (I : InjectiveResolution X)

/-- **Coefficient square of the homotopy reader.** The native derived
coefficient map followed by the \(G\)-reader equals the \(F\)-reader
followed by the actual coefficient map of \(I\).

Source: derived here. -/
@[reassoc]
theorem isoRightDerivedToHomotopyCategoryObj_hom_coefficient_naturality (α : F ⟶ G) :
    (α.rightDerivedToHomotopyCategory).app X ≫
        (I.isoRightDerivedToHomotopyCategoryObj G).hom =
      (I.isoRightDerivedToHomotopyCategoryObj F).hom ≫
        (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) := by
  simp only [I.rightDerivedToHomotopyCategory_app_eq α, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- **Coefficient square of the ordinary cohomology reader.** The
comparison \(R^nF(X)\cong H^n(F(I))\) commutes with the same coefficient
transformation on the original resolution complex.

Source: derived here. -/
@[reassoc]
theorem isoRightDerivedObj_hom_coefficient_naturality (α : F ⟶ G) (n : ℕ) :
    (α.rightDerived n).app X ≫ (I.isoRightDerivedObj G n).hom =
      (I.isoRightDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) n := by
  let H := HomotopyCategory.homologyFunctor D (ComplexShape.up ℕ) n
  let B := HomotopyCategory.homologyFunctorFactors D (ComplexShape.up ℕ) n
  let t := (NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex
  have h := congrArg H.map (I.isoRightDerivedToHomotopyCategoryObj_hom_coefficient_naturality α)
  simp only [Functor.map_comp] at h
  change H.map (α.rightDerivedToHomotopyCategory.app X) ≫
      (H.map (I.isoRightDerivedToHomotopyCategoryObj G).hom ≫
        B.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) =
    (H.map (I.isoRightDerivedToHomotopyCategoryObj F).hom ≫
        B.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) ≫
      HomologicalComplex.homologyMap t n
  calc
    _ = (H.map (α.rightDerivedToHomotopyCategory.app X) ≫
        H.map (I.isoRightDerivedToHomotopyCategoryObj G).hom) ≫
          B.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) := by
      simp only [Category.assoc]
    _ = (H.map (I.isoRightDerivedToHomotopyCategoryObj F).hom ≫
        H.map ((HomotopyCategory.quotient D (ComplexShape.up ℕ)).map t)) ≫
          B.hom.app ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) := by
      rw [h]
    _ = H.map (I.isoRightDerivedToHomotopyCategoryObj F).hom ≫
        B.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
          HomologicalComplex.homologyMap t n := by
      rw [Category.assoc, B.hom.naturality t]
    _ = _ := by simp only [Category.assoc]

/-- **Inverse coefficient square.** The inverse native reader has the
corresponding square with the same ordinary coefficient map.

Source: derived here. -/
@[reassoc]
theorem isoRightDerivedObj_inv_coefficient_naturality (α : F ⟶ G) (n : ℕ) :
    (I.isoRightDerivedObj F n).inv ≫ (α.rightDerived n).app X =
      HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℕ)).app I.cocomplex) n ≫
        (I.isoRightDerivedObj G n).inv := by
  apply (cancel_mono (I.isoRightDerivedObj G n).hom).mp
  simp only [Category.assoc, I.isoRightDerivedObj_hom_coefficient_naturality α n,
    Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end CategoryTheory.InjectiveResolution
