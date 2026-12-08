/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnDifference
public import MathlibExt.Algebra.Homology.SequentialCompletionCoefficients

/-!
# Arbitrary additive coefficient images of cofinal completion

An additive functor Φ maps the negative-cyclic complex and its finite
columns to actual cochain complexes. The limit-post map, followed by
cofinal restriction and the limit-to-homotopy-limit comparison, gives a
completion map for this image without requiring Φ to be exact.

Mapped finite-column degree sections make the reindexed difference
epimorphic. If the cochain functor induced by Φ preserves the original
finite-column tower limit, the completion map is a quasi-isomorphism.
Its cohomology is H(Φ(M)), with no identification with Φ(H(M)) asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u uD vD

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageCompletion

variable {R : Type u} [CommRing R]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D]
  [HasCountableProducts (CochainComplex D ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex D ℤ)]
  (Φ : ModuleCat.{u} R ⥤ D) [Φ.Additive]
  {G : GradedMixed R} {p : ℤ} (M : NegativeCyclicModel G p)
  (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial]

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

abbrev tower : ℕᵒᵖ ⥤ CochainComplex D ℤ :=
  ι ⋙ (ColumnTower.tower M ⋙ F)

def strictMap : F.obj M.complex ⟶ limit (tower Φ M ι) :=
  F.map (ColumnLimit.productLimitIso M).hom ≫
    limit.post (ColumnTower.tower M) F ≫
    limit.pre (ColumnTower.tower M ⋙ F) ι

@[reassoc]
theorem strictMap_projection (n : ℕᵒᵖ) :
    strictMap Φ M ι ≫ limit.π (tower Φ M ι) n =
      F.map (FiniteColumns.projection M (CofinalColumnLimit.width ι n)) := by
  simp only [strictMap, Category.assoc]
  rw [limit.pre_π, limit.post_π, ← F.map_comp, ColumnLimit.productLimitIso_hom_π]

def holim : CochainComplex D ℤ := CochainComplex.sequentialHomotopyLimit (tower Φ M ι)

def comparison : F.obj M.complex ⟶ holim Φ M ι :=
  strictMap Φ M ι ≫ CochainComplex.sequentialLimitToHomotopyLimit (tower Φ M ι)

@[reassoc]
theorem comparison_first (q : ℤ) :
    (comparison Φ M ι).f q ≫
        CochainComplex.sequentialHomotopyLimitFirst (tower Φ M ι) q =
      (strictMap Φ M ι).f q ≫ (sequentialLimitToProduct (tower Φ M ι)).f q := by
  simp only [comparison, HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.sequentialLimitToHomotopyLimit_first]

@[reassoc]
theorem comparison_second (q : ℤ) :
    (comparison Φ M ι).f q ≫
        CochainComplex.sequentialHomotopyLimitSecond (tower Φ M ι) q = 0 := by
  simp only [comparison, HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.sequentialLimitToHomotopyLimit_second, comp_zero]

@[reassoc]
theorem comparison_first_projection (q : ℤ) (k : ℕ) :
    (comparison Φ M ι).f q ≫
        CochainComplex.sequentialHomotopyLimitFirst (tower Φ M ι) q ≫
        (Pi.π (fun n : ℕ => (tower Φ M ι).obj (op n)) k).f q =
      Φ.map ((FiniteColumns.projection M (CofinalColumnLimit.width ι (op k))).f q) := by
  rw [← Category.assoc, comparison_first, Category.assoc]
  have h := congrArg (fun a => a.f q) (sequentialLimitToProduct_π (tower Φ M ι) k)
  rw [← HomologicalComplex.comp_f, h, ← HomologicalComplex.comp_f, strictMap_projection]
  rfl

theorem difference_epi : Epi (sequentialDifference (tower Φ M ι)) :=
  CofinalColumnDifference.mappedDifference_epi M ι Φ

section LimitPreservation

variable [PreservesLimit (ColumnTower.tower M) F]

instance strictMap_isIso : IsIso (strictMap Φ M ι) := by
  dsimp only [strictMap]
  infer_instance

instance comparison_quasiIso : QuasiIso (comparison Φ M ι) := by
  haveI := CochainComplex.sequentialLimitToHomotopyLimit_quasiIso
    (tower Φ M ι) (difference_epi Φ M ι)
  dsimp only [comparison]
  infer_instance

def homologyIso (q : ℤ) : (F.obj M.complex).homology q ≅ (holim Φ M ι).homology q :=
  asIso (homologyMap (comparison Φ M ι) q)

@[simp]
theorem homologyIso_hom (q : ℤ) :
    (homologyIso Φ M ι q).hom = homologyMap (comparison Φ M ι) q := rfl

end LimitPreservation

variable {κ : ℕᵒᵖ ⥤ ℕᵒᵖ} [κ.Initial] (a : ι ⟶ κ)

def indexMap : holim Φ M ι ⟶ holim Φ M κ :=
  CochainComplex.sequentialHomotopyLimitMap
    (Functor.whiskerRight a (ColumnTower.tower M ⋙ F))

@[reassoc]
theorem strictMap_index :
    strictMap Φ M ι ≫ limMap (Functor.whiskerRight a (ColumnTower.tower M ⋙ F)) =
      strictMap Φ M κ := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limMap_π, ← Category.assoc, strictMap_projection,
    strictMap_projection]
  change F.map (FiniteColumns.projection M (CofinalColumnLimit.width ι n)) ≫
      F.map (FiniteColumns.bonding M (leOfHom (a.app n).unop)) =
    F.map (FiniteColumns.projection M (CofinalColumnLimit.width κ n))
  rw [← F.map_comp, FiniteColumns.projection_bonding]

@[reassoc]
theorem comparison_index :
    comparison Φ M ι ≫ indexMap Φ M ι a = comparison Φ M κ := by
  simp only [comparison, indexMap, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_naturality,
    ← Category.assoc, strictMap_index]

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

def map : holim Φ M ι ⟶ holim Φ N ι :=
  CochainComplex.sequentialHomotopyLimitMap
    (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F))

@[reassoc]
theorem strictMap_model :
    strictMap Φ M ι ≫ limMap
        (Functor.whiskerLeft ι (Functor.whiskerRight (ColumnTower.map M N f g hg) F)) =
      F.map g ≫ strictMap Φ N ι := by
  apply limit.hom_ext
  intro n
  rw [Category.assoc, limMap_π, ← Category.assoc, strictMap_projection,
    Category.assoc, strictMap_projection]
  change F.map (FiniteColumns.projection M (CofinalColumnLimit.width ι n)) ≫
      F.map (ColumnMaps.map f M N g hg (CofinalColumnLimit.width ι n)) =
    F.map g ≫ F.map (FiniteColumns.projection N (CofinalColumnLimit.width ι n))
  rw [← F.map_comp, ← F.map_comp, ColumnMaps.projection_map]

@[reassoc]
theorem comparison_model :
    comparison Φ M ι ≫ map Φ M ι N f g hg = F.map g ≫ comparison Φ N ι := by
  simp only [comparison, map, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_naturality,
    ← Category.assoc, strictMap_model, Category.assoc]

theorem homology_model (q : ℤ)
    [PreservesLimit (ColumnTower.tower M) F] [PreservesLimit (ColumnTower.tower N) F] :
    homologyMap (F.map g) q ≫ (homologyIso Φ N ι q).hom =
      (homologyIso Φ M ι q).hom ≫ homologyMap (map Φ M ι N f g hg) q := by
  simpa only [homologyIso_hom, ← homologyMap_comp] using
    congrArg (fun b => homologyMap b q) (comparison_model Φ M ι N f g hg).symm

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalFunctorImageCompletion
