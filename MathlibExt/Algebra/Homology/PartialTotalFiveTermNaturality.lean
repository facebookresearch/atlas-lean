/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalEndpointNaturality
public import MathlibExt.Algebra.Homology.PartialTotalFiveTerm

/-!
# Naturality of the first-quadrant five-term sequence

The native page-three kernel and cokernel maps preserve the original
spectral-sequence morphism. Endpoint stabilization preserves the same maps
on the successive total-homology images. These two facts prove all three
edge squares and the transgression square of the partial-total five-term
sequence.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

@[reassoc]
private lemma stablePageIso_inv_naturality (φ : B ⟶ B')
    (r : ℤ) (hr : 1 ≤ r) (p q : ℕ)
    (hleft : (p : ℤ) < r) (hright : (q : ℤ) + 2 ≤ r) :
    (partialTotalSpectralObjectMap φ).stableIntervalGradedMap
        (-(p : ℤ) - (q : ℤ)) ((core).le₁₂ (p, q)) ≫
        (B'.partialTotalStablePageImageCokernelIso r hr p q hleft hright).inv =
      (B.partialTotalStablePageImageCokernelIso r hr p q hleft hright).inv ≫
        ((partialTotalSpectralSequenceMap φ).hom r hr).f (p, q) := by
  have h := congrArg (fun a =>
    (B.partialTotalStablePageImageCokernelIso r hr p q hleft hright).inv ≫ a ≫
      (B'.partialTotalStablePageImageCokernelIso r hr p q hleft hright).inv)
    (partialTotalStablePageImageCokernelIso_naturality φ r hr p q hleft hright)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

private lemma firstColumnIso_inv_naturality (φ : B ⟶ B') :
    (partialTotalSpectralObjectMap φ).stableIntervalImageMap (-1) (0 : EInt) ≫
        B'.partialTotalH1FirstColumnIso.inv =
      B.partialTotalH1FirstColumnIso.inv ≫ ((partialTotalSpectralSequenceMap φ).hom 3).f (0, 1) := by
  simp only [partialTotalH1FirstColumnIso_inv, Category.assoc]
  rw [← (partialTotalSpectralObjectMap φ).stableIntervalGradedMap_π_assoc,
    stablePageIso_inv_naturality]
  simp only [Category.assoc]

/-- The page-three first-column comparison preserves the actual endpoint-image map. -/
@[reassoc]
lemma partialTotalH1FirstColumnIso_naturality (φ : B ⟶ B') :
    ((partialTotalSpectralSequenceMap φ).hom 3).f (0, 1) ≫ B'.partialTotalH1FirstColumnIso.hom =
      B.partialTotalH1FirstColumnIso.hom ≫
        (partialTotalSpectralObjectMap φ).stableIntervalImageMap (-1) (0 : EInt) := by
  apply (cancel_epi B.partialTotalH1FirstColumnIso.inv).1
  rw [← Category.assoc, ← firstColumnIso_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The degree-two stable quotient projection preserves the actual endpoint map. -/
@[reassoc]
lemma partialTotalH2LastColumnProjection_naturality (φ : B ⟶ B') :
    partialTotalEndpointMap φ 2 ≫ B'.partialTotalH2LastColumnProjection =
      B.partialTotalH2LastColumnProjection ≫
        ((partialTotalSpectralSequenceMap φ).hom 3).f (2, 0) := by
  let Φ := partialTotalSpectralObjectMap φ
  let i := image.ι (B.partialTotalSpectralObject.stableIntervalStepToAbutment (-2) (2 : EInt))
  letI : IsIso i := B.partialTotalStageImageInclusion_isIso 2 2 (le_refl 2)
  apply (cancel_epi i).1
  simp only [Category.assoc]
  rw [← Φ.stableIntervalImageMap_ι_assoc,
    B'.partialTotalImageInclusion_comp_H2LastColumnProjection,
    ← Φ.stableIntervalGradedMap_π_assoc, stablePageIso_inv_naturality,
    ← B.partialTotalImageInclusion_comp_H2LastColumnProjection_assoc]

/-- The degree-two edge preserves the native full-total and page-two maps. -/
@[reassoc]
lemma partialTotalFiveTermFirst_naturality (φ : B ⟶ B') :
    partialTotalEndpointMap φ 2 ≫ B'.partialTotalFiveTermFirst =
      B.partialTotalFiveTermFirst ≫ ((partialTotalSpectralSequenceMap φ).hom 2).f (2, 0) := by
  simp only [partialTotalFiveTermFirst, Category.assoc]
  rw [partialTotalH2LastColumnProjection_naturality_assoc,
    CategoryTheory.SpectralSequence.firstQuadrantD2KernelInclusion_naturality]
  simp only [Category.assoc]

/-- The vertical-axis degree-one edge preserves the native page and endpoint maps. -/
@[reassoc]
lemma partialTotalFiveTermThird_naturality (φ : B ⟶ B') :
    ((partialTotalSpectralSequenceMap φ).hom 2).f (0, 1) ≫ B'.partialTotalFiveTermThird =
      B.partialTotalFiveTermThird ≫ partialTotalEndpointMap φ 1 := by
  simp only [partialTotalFiveTermThird_eq, Category.assoc]
  rw [CategoryTheory.SpectralSequence.firstQuadrantD2CokernelProjection_naturality_assoc,
    partialTotalH1FirstColumnIso_naturality_assoc,
    (partialTotalSpectralObjectMap φ).stableIntervalImageMap_ι]
  simp only [Category.assoc]

/-- The horizontal-axis degree-one edge preserves the native endpoint and page maps. -/
@[reassoc]
lemma partialTotalFiveTermLast_naturality (φ : B ⟶ B') :
    partialTotalEndpointMap φ 1 ≫ B'.partialTotalFiveTermLast =
      B.partialTotalFiveTermLast ≫ ((partialTotalSpectralSequenceMap φ).hom 2).f (1, 0) := by
  let Φ := partialTotalSpectralObjectMap φ
  let i := image.ι (B.partialTotalSpectralObject.stableIntervalStepToAbutment (-1) (1 : EInt))
  letI : IsIso i := B.partialTotalStageImageInclusion_isIso 1 1 (le_refl 1)
  apply (cancel_epi i).1
  simp only [Category.assoc]
  rw [← Φ.stableIntervalImageMap_ι_assoc,
    B'.partialTotalImageInclusion_comp_FiveTermLast,
    ← Φ.stableIntervalGradedMap_π_assoc, stablePageIso_inv_naturality,
    ← B.partialTotalImageInclusion_comp_FiveTermLast_assoc]

/-- The map of five-term sequences induced by the same native partial-total construction. -/
def partialTotalFiveTermMap (φ : B ⟶ B') : B.partialTotalFiveTerm ⟶ B'.partialTotalFiveTerm :=
  homMk₄ (partialTotalEndpointMap φ 2) (((partialTotalSpectralSequenceMap φ).hom 2).f (2, 0))
    (((partialTotalSpectralSequenceMap φ).hom 2).f (0, 1)) (partialTotalEndpointMap φ 1)
    (((partialTotalSpectralSequenceMap φ).hom 2).f (1, 0))
    (partialTotalFiveTermFirst_naturality φ).symm
    (((partialTotalSpectralSequenceMap φ).hom 2).comm (2, 0) (0, 1)).symm
    (partialTotalFiveTermThird_naturality φ).symm
    (partialTotalFiveTermLast_naturality φ).symm

end HomologicalComplex₂
