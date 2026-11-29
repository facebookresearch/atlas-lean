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

import MathlibExt.Algebra.Homology.SpectralSequence.FirstPageRowNaturality
import MathlibExt.Algebra.Homology.SpectralSequence.SingleRow
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Integral first-page row maps

Each page has ℤ on row zero and zero elsewhere, with zero differentials. The successor
isomorphisms are the native zero-differential homology coordinates. Multiplication by 2
on every page is a genuine spectral-sequence morphism; restricting it to the first-page
row and passing to homology gives the same nonzero value 2 through the second-page chart.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace IntegralFirstPageRowTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev shape (r : ℤ) := ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)

private def page (r : ℤ) : HomologicalComplex C (shape r) where
  X pq := if pq.2 = 0 then Z else 0
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def pageHomologyIso (r : ℤ) (pq : ℤ × ℤ) :
    (page r).homology pq ≅ (page r).X pq :=
  (ShortComplex.HomologyData.ofZeros ((page r).sc pq) rfl rfl).left.homologyIso

private def S : CohomologicalSpectralSequence C 1 where
  page r _ := page r
  iso r r' pq _ _ := pageHomologyIso r pq ≪≫ eqToIso (by rfl)

private def twice : S ⟶ S where
  hom r _ := 𝟙 (page r) + 𝟙 (page r)
  comm r r' pq h _ := by
    subst r'
    simp only [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_id,
      HomologicalComplex.add_f, HomologicalComplex.id_f,
      CategoryTheory.Preadditive.add_comp, CategoryTheory.Preadditive.comp_add,
      Category.id_comp, Category.comp_id]

private theorem rowSupport (p q : ℤ) (hq : q ≠ 0) : IsZero ((S.page 1).X (p, q)) := by
  change IsZero (if q = 0 then Z else (0 : C))
  simpa only [if_neg hq] using (isZero_zero : IsZero (0 : C))

private abbrev R := S.firstPageRow 0

private def secondPageIso : (S.page 2).X (0, 0) ≅ Z := eqToIso (by rfl)
private def rowToSecond := S.firstPageRowSecondPageIso 0 0
private def rowMap := CategoryTheory.SpectralSequence.firstPageRowMap (twice.hom 1 le_rfl) 0

private theorem rowMap_eq : rowMap = 𝟙 R + 𝟙 R := by
  ext p
  rfl

private def unitRow : ↥(R.homology 0) := rowToSecond.inv.hom (secondPageIso.inv.hom 1)

example : CategoryTheory.SpectralSequence.firstPageRowMap (𝟙 (S.page 1)) 0 = 𝟙 R :=
  CategoryTheory.SpectralSequence.firstPageRowMap_id S 0

example : CategoryTheory.SpectralSequence.firstPageRowMap
    (twice.hom 1 le_rfl ≫ twice.hom 1 le_rfl) 0 = rowMap ≫ rowMap :=
  CategoryTheory.SpectralSequence.firstPageRowMap_comp _ _ 0

example : HomologicalComplex.homologyMap rowMap 0 ≫ rowToSecond.hom =
    rowToSecond.hom ≫ (twice.hom 2 (by omega)).f (0, 0) :=
  CategoryTheory.SpectralSequence.firstPageRowSecondPageIso_naturality twice 0 0

private theorem row_unit : rowToSecond.hom.hom unitRow = secondPageIso.inv.hom (1 : ℤ) := by
  have h := congrArg (fun f : (S.page 2).X (0, 0) ⟶ (S.page 2).X (0, 0) =>
    f.hom (secondPageIso.inv.hom (1 : ℤ))) rowToSecond.inv_hom_id
  simpa only [unitRow, ModuleCat.comp_apply, ModuleCat.id_apply] using h

private theorem mapped_unit : secondPageIso.hom.hom
    (rowToSecond.hom.hom ((HomologicalComplex.homologyMap rowMap 0).hom unitRow)) = 2 := by
  have h := congrArg (fun f : R.homology 0 ⟶ (S.page 2).X (0, 0) => f.hom unitRow)
    (CategoryTheory.SpectralSequence.firstPageRowSecondPageIso_naturality twice 0 0)
  change rowToSecond.hom.hom ((HomologicalComplex.homologyMap rowMap 0).hom unitRow) =
      ((twice.hom 2 (by omega)).f (0, 0)).hom (rowToSecond.hom.hom unitRow) at h
  rw [h, row_unit]
  change (1 : ℤ) + 1 = 2
  rfl

example : secondPageIso.hom.hom (rowToSecond.hom.hom unitRow) = 1 := by
  rw [row_unit]
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) secondPageIso.inv_hom_id
  simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using h

example : secondPageIso.hom.hom
    (rowToSecond.hom.hom ((HomologicalComplex.homologyMap rowMap 0).hom unitRow)) = 2 :=
  mapped_unit

example : (HomologicalComplex.homologyMap rowMap 0).hom unitRow ≠ 0 := by
  intro h
  have hn := mapped_unit
  rw [h, map_zero, map_zero] at hn
  exact (by decide : (0 : ℤ) ≠ 2) hn

example : (S.singleRowPageIso rowSupport 5 (by omega) (0, 0)).hom ≫
    (twice.hom 5 (by omega)).f (0, 0) =
      (twice.hom 2 (by omega)).f (0, 0) ≫
        (S.singleRowPageIso rowSupport 5 (by omega) (0, 0)).hom :=
  (twice.singleRowPageIso_naturality rowSupport rowSupport 5 (by omega) (0, 0)).symm

end IntegralFirstPageRowTests
