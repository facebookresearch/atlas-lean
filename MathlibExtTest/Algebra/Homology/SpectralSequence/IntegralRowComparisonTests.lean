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

import MathlibExt.Algebra.Homology.SpectralSequenceRowProductComparison
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A nonzero row-isomorphism comparison on the second page

The actual integral row-zero spectral sequence has native zero-differential homology
successors. Negating its row is an involutive cochain isomorphism. The general row-to-E₂
comparison transports this map, sends the unit to−1 and has an actual inverse round trip.
This client tests row comparison; it assumes no interval product or product law.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence
open scoped ZeroObject

namespace IntegralRowComparisonTests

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

private abbrev S : CohomologicalSpectralSequence C 1 where
  page r _ := page r
  iso r r' pq _ _ := pageHomologyIso r pq ≪≫ eqToIso (by rfl)

private abbrev R := S.firstPageRow 0
private def negIso : R ≅ R where
  hom := -𝟙 R
  inv := -𝟙 R
  hom_inv_id := by simp
  inv_hom_id := by simp

private abbrev E := (S.page 2).X (0, 0)
private abbrev e₂ : E ≅ Z := eqToIso (by rfl)
private abbrev rowToSecond := S.firstPageRowSecondPageIso 0 0
private abbrev comparison : E ≅ E := firstPageRowSecondPageIsoOfIso 0 0 negIso 0
private abbrev unitE : ↥E := e₂.inv.hom (1 : ℤ)

private theorem comparison_square : rowToSecond.hom ≫ comparison.hom =
    HomologicalComplex.homologyMap negIso.hom 0 ≫ rowToSecond.hom :=
  firstPageRowSecondPageIsoOfIso_homology 0 0 negIso 0

example : rowToSecond.hom ≫ comparison.hom =
    HomologicalComplex.homologyMap negIso.hom 0 ≫ rowToSecond.hom := comparison_square

example : comparison.hom ≫ comparison.inv = 𝟙 E := comparison.hom_inv_id

example : e₂.hom.hom (comparison.hom.hom unitE) = (-1 : ℤ) := by
  have h : HomologicalComplex.homologyMap negIso.hom 0 = -𝟙 (R.homology 0) := by
    change HomologicalComplex.homologyMap (-𝟙 R) 0 = -𝟙 _
    rw [HomologicalComplex.homologyMap_neg, HomologicalComplex.homologyMap_id]
  change e₂.hom.hom
    ((rowToSecond.inv ≫ HomologicalComplex.homologyMap negIso.hom 0 ≫ rowToSecond.hom).hom
      unitE) = -1
  rw [h]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    ModuleCat.hom_id, LinearMap.neg_apply, LinearMap.id_apply, map_neg]
  have hu := congrArg (fun f : E ⟶ E => f.hom unitE) rowToSecond.inv_hom_id
  have he := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) e₂.inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at hu he
  rw [hu]
  exact congrArg Neg.neg he

example : comparison.hom.hom unitE ≠ 0 := by
  intro h
  have he := congrArg (fun f : E ⟶ E => f.hom unitE) comparison.hom_inv_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at he
  rw [h, map_zero] at he
  have hu := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) e₂.inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at hu
  rw [← he, map_zero] at hu
  exact (by decide : (0 : ℤ) ≠ 1) hu

end IntegralRowComparisonTests
