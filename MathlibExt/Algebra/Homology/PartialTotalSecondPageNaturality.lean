/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalFirstPageNaturality

/-!
# Naturality of the second-page vertical-homology computation

The native page transition, restriction homology, and fixed-row first-page
comparison each preserve a bicomplex map. Their composite identifies the
actual second-page map with horizontal homology of the induced map on
vertical homology complexes.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

/-- The computed second-page map is horizontal homology of the original vertical-homology map. -/
@[reassoc]
lemma partialTotalSecondPageVerticalHomologyIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    ((partialTotalSpectralSequenceMap φ).hom 2).f (p, q) ≫
        (B'.partialTotalSecondPageVerticalHomologyIso p q).hom =
      (B.partialTotalSecondPageVerticalHomologyIso p q).hom ≫
        HomologicalComplex.homologyMap (verticalHomologyComplexMap φ q) p := by
  have h := congrArg (fun a => HomologicalComplex.homologyMap a p)
    (partialTotalFirstPageVerticalHomologyIso_naturality φ q)
  simp only [HomologicalComplex.homologyMap_comp] at h
  simp only [partialTotalSecondPageVerticalHomologyIso_hom, Category.assoc]
  rw [partialTotalSpectralSequencePageOneTwoIso_inv_naturality_assoc,
    partialTotalFirstPageRowRestrictionHomologyIso_inv_naturality_assoc, h]
  simp only [Category.assoc]

end HomologicalComplex₂
