/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.Algebra.Homology.TotalComplexSingle
public import MathlibExt.Algebra.Homology.TotalComplexSingleColumnUpNat
public import MathlibExt.Algebra.Homology.VerticalHomologyComplex
public import MathlibExtTest.Algebra.Homology.SignedTotalizationFixture

/-!
# Genuine single-row/column total coordinates and a nonzero vertical-homology differential

The two-term integral complexes have nonzero degree-zero and degree-one objects. Both inner
single-row totals and the outer single-column total preserve their actual summand coordinates.
A bicomplex of single-degree columns has induced horizontal homology differential times two;
its value on one is nonzero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex₂
open MathlibExtTest.Algebra.Homology.SignedTotalizationFixture

namespace MathlibExtTest.Algebra.Homology.SingleTotalVerticalClients

abbrev S := singleMapBicomplexFunctorUpNat.obj cochainColumn
abbrev T := singleMapBicomplexFunctorDownNat.obj column
abbrev U := singleColumnUpNat cochainColumn

example : S.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl ≫
    (singleMapTotalIsoUpNat cochainColumn).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (cochainColumn.X 0)).hom :=
  ιTotal_comp_singleMapTotalIsoUpNat_hom_single cochainColumn 0

example : S.ιTotal (ComplexShape.up ℕ) 1 0 1 rfl ≫
    (singleMapTotalIsoUpNat cochainColumn).hom.f 1 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (cochainColumn.X 1)).hom :=
  ιTotal_comp_singleMapTotalIsoUpNat_hom_single cochainColumn 1

example : T.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl ≫
    (single₀MapTotalIso column).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (column.X 0)).hom :=
  ιTotal_comp_singleMapTotalIsoDownNat_hom_single column 0

example : T.ιTotal (ComplexShape.down ℕ) 1 0 1 rfl ≫
    (single₀MapTotalIso column).hom.f 1 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (column.X 1)).hom :=
  ιTotal_comp_singleMapTotalIsoDownNat_hom_single column 1

example : U.ιTotal (ComplexShape.up ℕ) 0 0 0 rfl ≫
    (singleColumnUpNatTotalIso cochainColumn).hom.f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 cochainColumn).hom.f 0 :=
  ιTotal_comp_toSingleColumnUpNat cochainColumn 0

example : U.ιTotal (ComplexShape.up ℕ) 0 1 1 rfl ≫
    (singleColumnUpNatTotalIso cochainColumn).hom.f 1 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 cochainColumn).hom.f 1 :=
  ιTotal_comp_toSingleColumnUpNat cochainColumn 1

example : U.X 0 ≅ cochainColumn :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 cochainColumn

/-- Single-degree columns with a genuine nonzero horizontal map. -/
abbrev V := (ChainComplex.single₀ C).obj Z

def h : V ⟶ V := (ChainComplex.single₀ C).map ((2 : ℤ) • 𝟙 Z)

abbrev BV : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) := downPair h

/-- Native homology of the degree-zero single complex. -/
def e : V.homology 0 ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 Z

lemma vertical_coordinate :
    e.inv ≫ (BV.verticalHomologyComplexOfShapes 0).d 1 0 ≫ e.hom = (2 : ℤ) • 𝟙 Z := by
  change e.inv ≫ HomologicalComplex.homologyMap h 0 ≫ e.hom = (2 : ℤ) • 𝟙 Z
  have hn := HomologicalComplex.singleObjHomologySelfIso_inv_naturality
    (ComplexShape.down ℕ) 0 ((2 : ℤ) • 𝟙 Z)
  change e.inv ≫ HomologicalComplex.homologyMap h 0 = ((2 : ℤ) • 𝟙 Z) ≫ e.inv at hn
  calc
    e.inv ≫ HomologicalComplex.homologyMap h 0 ≫ e.hom =
        (((2 : ℤ) • 𝟙 Z) ≫ e.inv) ≫ e.hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ e.hom) hn)
    _ = ((2 : ℤ) • 𝟙 Z) ≫ (e.inv ≫ e.hom) := Category.assoc _ _ _
    _ = (2 : ℤ) • 𝟙 Z := by rw [e.inv_hom_id, Category.comp_id]

example : (e.inv ≫ (BV.verticalHomologyComplexOfShapes 0).d 1 0 ≫ e.hom) (1 : ℤ) = 2 := by
  rw [vertical_coordinate]
  rfl

example : (BV.verticalHomologyComplexOfShapes 0).d 1 0 ≠ 0 := by
  intro hz
  change HomologicalComplex.homologyMap h 0 = (0 : V.homology 0 ⟶ V.homology 0) at hz
  have hzero : e.inv ≫ HomologicalComplex.homologyMap h 0 ≫ e.hom = 0 := by
    rw [hz, zero_comp, comp_zero]
  have hn : (2 : ℤ) • 𝟙 Z = 0 := vertical_coordinate.symm.trans hzero
  have hv := congrArg (fun f : Z ⟶ Z => f (1 : ℤ)) hn
  change (2 : ℤ) = 0 at hv
  exact (by decide : (2 : ℤ) ≠ 0) hv

end MathlibExtTest.Algebra.Homology.SingleTotalVerticalClients
