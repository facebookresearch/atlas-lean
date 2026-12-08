/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalFirstPageRowNaturality
public import MathlibExt.Algebra.Homology.PartialTotalPageTransitionNaturality
public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoordinates
public import MathlibExt.Algebra.Homology.SpectralObjectPageMapNaturality
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Naturality of first-page partial-total coordinates

A bicomplex map preserves each partial-total filtration step and its row
quotient. The native mapping-cone map therefore commutes with the first-page
row comparison. Extension homology and removal of the row sign retain the
same component homology map. This proves the coefficient square for the
fixed-row complex used to compute the second page.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat
local notation "E" => ComplexShape.embeddingDownNat.extendFunctor C
local notation "K" => HomotopyCategory.composableArrowsFunctor C

/-- The actual fixed-row first-page complex compares naturally with vertical homology. -/
@[reassoc]
lemma partialTotalFirstPageVerticalHomologyIso_naturality (φ : B ⟶ B') (q : ℕ) :
    HomologicalComplex.restrictionMap ((partialTotalSpectralSequenceMap φ).hom 1)
        (partialTotalFirstPageRowEmbedding q) ≫
        (B'.partialTotalFirstPageVerticalHomologyIso q).hom =
      (B.partialTotalFirstPageVerticalHomologyIso q).hom ≫
        verticalHomologyComplexMap φ q := by
  ext p
  simp only [partialTotalFirstPageVerticalHomologyIso, Iso.trans_hom,
    HomologicalComplex.comp_f, partialTotalFirstPageSignedVerticalHomologyIso_hom_f]
  rw [← Category.assoc, partialTotalSpectralSequenceFirstPageRowIso_naturality,
    Category.assoc, ← Category.assoc
      (HomologicalComplex.homologyMap (totalRowMap φ p) (p + q)),
    totalRowHomologyIso_naturality]
  simp only [partialTotalSignedVerticalHomologyIso, HomologicalComplex.Hom.isoOfComponents,
    Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, Category.comp_id,
    Category.assoc]

end HomologicalComplex₂
