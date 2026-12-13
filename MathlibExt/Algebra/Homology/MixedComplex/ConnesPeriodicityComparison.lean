/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesCoefficientComparison
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesCoordinates

/-!
# Coefficient comparison for native Connes periodicity

The zero-extension comparison is the native extension isomorphism followed
by the extended actual Connes total comparison. The original periodicity
map kills column zero and shifts each surviving column. Its coefficient
square follows on these actual supported summands, without homology or
flatness preservation assumptions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open HomologicalComplex

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasFiniteCoproducts C] [HasFiniteCoproducts D] (F : C ⥤ D) [F.Additive]

private abbrev periodicityEmbedding := ComplexShape.embeddingDown'Add (1 : ℕ) 2

/-- The actual coefficient comparison for the native zero-extended Connes total. -/
def connesMapExtendedTotalIso (M : MixedComplex C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (M.connesTotal.extend periodicityEmbedding) ≅
      (F.mapMixedComplexObj M).connesTotal.extend periodicityEmbedding :=
  ((F.mapHomologicalComplexExtendIso periodicityEmbedding).app M.connesTotal).symm ≪≫
    (periodicityEmbedding.extendFunctor D).mapIso (connesMapTotalIso F M)

/-- The native supported extension coordinate is mapped through the same
original total comparison. -/
@[reassoc]
theorem connesMapExtendedTotalIso_hom_f (M : MixedComplex C) (k j : ℕ) (hk : k + 2 = j) :
    (connesMapExtendedTotalIso F M).hom.f j ≫
        ((F.mapMixedComplexObj M).connesTotal.extendXIso periodicityEmbedding hk).hom =
      F.map (M.connesTotal.extendXIso periodicityEmbedding hk).hom ≫
        (connesMapTotalIso F M).hom.f k := by
  let e := (F.mapHomologicalComplexExtendIso periodicityEmbedding).app M.connesTotal
  let L := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.connesTotal
  have he := F.mapHomologicalComplexExtendIso_hom_app_f periodicityEmbedding
    M.connesTotal k j hk
  have hi : e.hom.f j ≫ e.inv.f j = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f => f.f j) e.hom_inv_id
  have he' : e.inv.f j ≫ (L.extendXIso periodicityEmbedding hk).hom =
      F.map (M.connesTotal.extendXIso periodicityEmbedding hk).hom := by
    apply (cancel_epi e.hom.f j).1
    rw [← Category.assoc, hi, Category.id_comp]
    exact he.symm
  change (e.inv.f j ≫ (HomologicalComplex.extendMap
      (connesMapTotalIso F M).hom periodicityEmbedding).f j) ≫ _ = _
  rw [Category.assoc, HomologicalComplex.extendMap_f _ periodicityEmbedding hk]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, he']

/-- Mapping the original Connes periodicity and comparing its extended target
equals periodicity of the actual mapped mixed complex. -/
@[reassoc]
theorem map_connesPeriodicity (M : MixedComplex C) :
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).map M.connesPeriodicity ≫
        (connesMapExtendedTotalIso F M).hom =
      (connesMapTotalIso F M).hom ≫ (F.mapMixedComplexObj M).connesPeriodicity := by
  apply HomologicalComplex.hom_ext
  intro j
  change F.map (M.connesPeriodicity.f j) ≫ (connesMapExtendedTotalIso F M).hom.f j =
    (connesMapTotalIso F M).hom.f j ≫ (F.mapMixedComplexObj M).connesPeriodicity.f j
  apply (cancel_epi (connesMapTotalIso F M).inv.f j).1
  have hi : (connesMapTotalIso F M).inv.f j ≫ (connesMapTotalIso F M).hom.f j = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f => f.f j) (connesMapTotalIso F M).inv_hom_id
  simp only [← Category.assoc, hi, Category.id_comp]
  apply connesTotal_hom_ext (F.mapMixedComplexObj M)
  intro p n q hn h
  simp only [Category.assoc]
  rw [connesSummandι_connesMapTotalIso_inv_assoc]
  cases p with
    | zero =>
      rw [← Category.assoc, ← F.map_comp, connesPeriodicity_f,
        M.connesSummandι_periodicityF_zero n q j hn h, F.map_zero, zero_comp,
        connesPeriodicity_f,
        (F.mapMixedComplexObj M).connesSummandι_periodicityF_zero n q j hn h]
    | succ p =>
      let k := j - 2
      have hk : k + 2 = j := by dsimp [k]; omega
      apply (cancel_mono
        ((F.mapMixedComplexObj M).connesTotal.extendXIso periodicityEmbedding hk).hom).1
      simp only [Category.assoc]
      rw [connesMapExtendedTotalIso_hom_f]
      rw [← Category.assoc, ← F.map_comp, ← Category.assoc, ← F.map_comp,
        Category.assoc, connesPeriodicity_f, M.connesSummandι_periodicityF p n q j k hn h hk,
        connesPeriodicity_f,
        (F.mapMixedComplexObj M).connesSummandι_periodicityF p n q j k hn h hk,
        map_connesSummandι_connesMapTotalIso_hom]

end MixedComplex
