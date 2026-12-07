/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyMaps

/-!
# Native derived values and original maps of injective zero families

The earned varying-degree product K-injectivity makes the original native
right-derived unit invertible on an injective zero family. Its canonical
homology factors compute every integer degree as the original additive
coefficient value. The value of a family map is the literal coefficient
map in that degree, and a coefficient natural transformation has its
original component value. No exactness of the right coefficient functor
or boundedness of the original complex is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.ZeroDifferentialFamilyDerivedValues

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive]

abbrev H (q : ℤ) := HomologicalComplexUpToQuasiIso.homologyFunctor D (ComplexShape.up ℤ) q

variable (X : ℤ → C) [∀ q : ℤ, Injective (X q)]

local instance : (ZeroDifferentialFamily.complex X).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective X

def homologyValueIso (q : ℤ) :
    (H (D := D) q).obj ((UnboundedRightDerived.functor F).obj
      (DerivedCategory.Q.obj (ZeroDifferentialFamily.complex X))) ≅ F.obj (X q) :=
  (H (D := D) q).mapIso (ZeroDifferentialFamilyMaps.derivedValueIso F X) ≪≫
    (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).app
      (ZeroDifferentialFamily.complex (fun q => F.obj (X q))) ≪≫
    ZeroDifferentialFamily.homologyIso (fun q => F.obj (X q)) q

/-- The native unit readout retains the actual coefficient cochain map
and the original zero-differential homology quotient and inclusion. -/
@[reassoc]
theorem unit_value (q : ℤ) :
    (H (D := D) q).map (UnboundedRightDerived.unit F (ZeroDifferentialFamily.complex X)) ≫
        (homologyValueIso F X q).hom =
      (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D (ComplexShape.up ℤ) q).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (ZeroDifferentialFamily.complex X)) ≫
        homologyMap (ZeroDifferentialFamilyMaps.coefficientIso F X).hom q ≫
        (ZeroDifferentialFamily.homologyIso (fun q => F.obj (X q)) q).hom := by
  dsimp only [homologyValueIso, ZeroDifferentialFamilyMaps.derivedValueIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc]
  simp only [UnboundedRightDerived.computationIso, asIso_inv,
    IsIso.hom_inv_id_assoc, Functor.map_id, Category.id_comp]
  rw [(HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
    (ComplexShape.up ℤ) q).hom.naturality_assoc]

variable {X} {Y : ℤ → C} [∀ q : ℤ, Injective (Y q)]

local instance : (ZeroDifferentialFamily.complex Y).IsKInjective :=
  ZeroDifferentialFamilyProduct.complex_isKInjective Y

@[reassoc]
theorem derived_map_value (f : ∀ q, X q ⟶ Y q) :
    (UnboundedRightDerived.functor F).map (DerivedCategory.Q.map (ZeroDifferentialFamily.map f)) ≫
        (ZeroDifferentialFamilyMaps.derivedValueIso F Y).hom =
      (ZeroDifferentialFamilyMaps.derivedValueIso F X).hom ≫
        DerivedCategory.Q.map (ZeroDifferentialFamily.map (fun q => F.map (f q))) := by
  dsimp only [ZeroDifferentialFamilyMaps.derivedValueIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, UnboundedRightDerivedModels.computation_naturality,
    Category.assoc, ← Functor.map_comp,
    ZeroDifferentialFamilyMaps.coefficientIso_naturality, Functor.map_comp]
  simp only [Category.assoc]

@[reassoc]
theorem homology_map_value (f : ∀ q, X q ⟶ Y q) (q : ℤ) :
    (H (D := D) q).map ((UnboundedRightDerived.functor F).map
        (DerivedCategory.Q.map (ZeroDifferentialFamily.map f))) ≫
        (homologyValueIso F Y q).hom =
      (homologyValueIso F X q).hom ≫ F.map (f q) := by
  dsimp only [homologyValueIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, derived_map_value, Functor.map_comp,
    Category.assoc, (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
      (ComplexShape.up ℤ) q).hom.naturality_assoc,
    ZeroDifferentialFamilyMaps.homology_map]
  simp only [Category.assoc]

variable {F} {G : C ⥤ D} [G.Additive]

@[reassoc]
theorem cochain_coefficient_value (τ : F ⟶ G) :
    (τ.mapHomologicalComplex (ComplexShape.up ℤ)).app (ZeroDifferentialFamily.complex X) ≫
        (ZeroDifferentialFamilyMaps.coefficientIso G X).hom =
      (ZeroDifferentialFamilyMaps.coefficientIso F X).hom ≫
        ZeroDifferentialFamily.map (fun q => τ.app (X q)) := by
  ext q
  change τ.app (X q) ≫ 𝟙 _ = 𝟙 _ ≫ τ.app (X q)
  simp only [Category.id_comp, Category.comp_id]

@[reassoc]
theorem derived_coefficient_value (τ : F ⟶ G) :
    (UnboundedRightDerivedNatTrans.map τ).app (DerivedCategory.Q.obj (ZeroDifferentialFamily.complex X)) ≫
        (ZeroDifferentialFamilyMaps.derivedValueIso G X).hom =
      (ZeroDifferentialFamilyMaps.derivedValueIso F X).hom ≫
        DerivedCategory.Q.map (ZeroDifferentialFamily.map (fun q => τ.app (X q))) := by
  dsimp only [ZeroDifferentialFamilyMaps.derivedValueIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, UnboundedRightDerivedModels.coefficient_computation,
    Category.assoc, ← Functor.map_comp, cochain_coefficient_value, Functor.map_comp]
  simp only [Category.assoc]

@[reassoc]
theorem homology_coefficient_value (τ : F ⟶ G) (q : ℤ) :
    (H (D := D) q).map ((UnboundedRightDerivedNatTrans.map τ).app
        (DerivedCategory.Q.obj (ZeroDifferentialFamily.complex X))) ≫
        (homologyValueIso G X q).hom =
      (homologyValueIso F X q).hom ≫ τ.app (X q) := by
  dsimp only [homologyValueIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, derived_coefficient_value, Functor.map_comp,
    Category.assoc, (HomologicalComplexUpToQuasiIso.homologyFunctorFactors D
      (ComplexShape.up ℤ) q).hom.naturality_assoc,
    ZeroDifferentialFamilyMaps.homology_map]
  simp only [Category.assoc]

end CochainComplex.ZeroDifferentialFamilyDerivedValues
