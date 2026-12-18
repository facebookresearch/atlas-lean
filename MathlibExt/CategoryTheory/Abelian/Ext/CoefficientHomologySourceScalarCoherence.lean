/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyScalarPresentation
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologySourceZeroTransport

/-!
# Original source/scalar coherence on actual coefficient presentations and homology

The original source cycle maps commute with scalar restriction on their actual
middle vectors. Their native quotient maps therefore commute with the earned
presentation charts. Native homology retains that same square. Zero-homology
transport uses only the original source module component hypotheses and the
proved scalar reflection criterion, with no flatness assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B]
  {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)
  (χ : A →+* B) (S : ShortComplex (CoefficientObstructionDiagram C B)) (m : ℕ)

/-- **The actual original source presentation comparison commutes with scalar restriction.**
For original `a,χ,S,m`, \(Res_\chi P(a)\,e_{right}=e_{left}P(a)_{Res_\chi S}\).
Both paths retain the original source image of each actual cycle representative.

Source: actual source cycle coordinates and original identity-group scalar presentation charts.
-/
theorem source_scalarCoefficientPresentation_square :
    sourceCoefficientPresentationMap a (S.map (restrictFunctor χ)) m ≫
        (scalarCoefficientPresentationIso a.left χ S m).hom =
      (scalarCoefficientPresentationIso a.right χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map (sourceCoefficientPresentationMap a S m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  refine Quotient.inductionOn' z ?_
  intro x
  change (sourceCoefficientPresentationMap a (S.map (restrictFunctor χ)) m).hom
      (Submodule.Quotient.mk x) =
    (sourceCoefficientPresentationMap a S m).hom (Submodule.Quotient.mk x)
  rw [sourceCoefficientPresentationMap_mk, sourceCoefficientPresentationMap_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rw [sourceCoefficientCycleMap_val, sourceCoefficientCycleMap_val] <;> rfl

/-- **The actual original source homology comparison commutes with its earned scalar chart.**
For original `a,χ,S,m`, \(Res_\chi H(a)\,c_{right}=c_{left}H(a)_{Res_\chi S}\).
The comparison uses actual native presentation coordinates, without an input target isomorphism.

Source: proved source/scalar presentation coherence and earned native homology charts.
-/
theorem source_scalarCoefficientHomologyPresentation_square :
    (sourceCoefficientHomologyTransformation a m).app (S.map (restrictFunctor χ)) ≫
        (scalarCoefficientHomologyPresentationIso a.left χ S m).hom =
      (scalarCoefficientHomologyPresentationIso a.right χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((sourceCoefficientHomologyTransformation a m).app S) := by
  apply (cancel_mono ((ModuleCat.restrictScalars χ).map
    (coefficientHomologyPresentationIso a.left S m).hom)).1
  calc
    _ = (sourceCoefficientHomologyTransformation a m).app (S.map (restrictFunctor χ)) ≫
        ((coefficientHomologyPresentationIso a.left (S.map (restrictFunctor χ)) m).hom ≫
          (scalarCoefficientPresentationIso a.left χ S m).hom) := by
      rw [Category.assoc, scalarCoefficientHomologyPresentationIso_coordinate]
    _ = ((coefficientHomologyPresentationIso a.right (S.map (restrictFunctor χ)) m).hom ≫
          sourceCoefficientPresentationMap a (S.map (restrictFunctor χ)) m) ≫
        (scalarCoefficientPresentationIso a.left χ S m).hom := by
      rw [← Category.assoc, sourceCoefficientPresentationMap_homology]
    _ = (coefficientHomologyPresentationIso a.right (S.map (restrictFunctor χ)) m).hom ≫
        ((scalarCoefficientPresentationIso a.right χ S m).hom ≫
          (ModuleCat.restrictScalars χ).map (sourceCoefficientPresentationMap a S m)) := by
      rw [Category.assoc, source_scalarCoefficientPresentation_square]
    _ = ((scalarCoefficientHomologyPresentationIso a.right χ S m).hom ≫
          (ModuleCat.restrictScalars χ).map (coefficientHomologyPresentationIso a.right S m).hom) ≫
        (ModuleCat.restrictScalars χ).map (sourceCoefficientPresentationMap a S m) := by
      rw [← Category.assoc, scalarCoefficientHomologyPresentationIso_coordinate]
    _ = (scalarCoefficientHomologyPresentationIso a.right χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((coefficientHomologyPresentationIso a.right S m).hom ≫
            sourceCoefficientPresentationMap a S m) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (scalarCoefficientHomologyPresentationIso a.right χ S m).hom ≫
        (ModuleCat.restrictScalars χ).map
          ((sourceCoefficientHomologyTransformation a m).app S ≫
            (coefficientHomologyPresentationIso a.left S m).hom) := by
      rw [sourceCoefficientPresentationMap_homology]
    _ = _ := by rw [Functor.map_comp, Category.assoc]

/-- **Actual scalar change retains the original source zero-homology criterion.**
For original `a,χ,S,m`, actual first surjectivity, middle bijectivity, and right
injectivity over `B` give
\(H(Q_{right,A}^m(Res_\chi S))=0\iff H(Q_{left,B}^m(S))=0\).

Source: earned scalar zero reflection and actual original source cycle/boundary lifting.
-/
theorem source_scalarCoefficientHomology_zero_iff
    (h₁ : Function.Surjective (sourceModuleMap a S.X₁ m).hom)
    (h₂ : Function.Bijective (sourceModuleMap a S.X₂ m).hom)
    (h₃ : Function.Injective (sourceModuleMap a S.X₃ m).hom) :
    IsZero ((coefficientHomologyFunctor a.right m).obj (S.map (restrictFunctor χ))) ↔
      IsZero ((coefficientHomologyFunctor a.left m).obj S) :=
  (coefficientHomology_scalar_zero_iff a.right χ S m).trans
    (sourceCoefficientHomology_zero_iff a S m h₁ h₂ h₃)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
