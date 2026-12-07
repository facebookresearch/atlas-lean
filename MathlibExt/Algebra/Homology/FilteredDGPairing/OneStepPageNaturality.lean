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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.OneStepPageComparison
public import MathlibExt.Algebra.Homology.FilteredDGPairing.FiniteWindowNaturality

/-!
# Naturality of one-step native page charts

An original cochain map induces the one-step diagram map through the
native two-stage diagram. Its finite-to-total cohomology square gives
naturality of the weight chart. The literal quotient-to-page maps then
give naturality of the native page chart in both directions.

These equations use the actual skeletal page-map component and the
original cochain cohomology map, for every page `r≥1`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.OneStep

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The weight-to-total chart commutes with the original cochain coefficient map. -/
@[reassoc]
theorem cohomologyWeightIso_coefficient {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (w n : ℤ) :
    HomologicalComplex.homologyMap ((map f w).app (w : EInt)) n ≫
        (cohomologyWeightIso L w n).hom =
      (cohomologyWeightIso K w n).hom ≫ HomologicalComplex.homologyMap f n :=
  (Filtered.cohomologyToTotal_naturality (map f w) n w).symm

/-- The inverse weight chart retains the original finite cohomology coefficient map. -/
@[reassoc]
theorem cohomologyWeightIso_inv_coefficient {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (w n : ℤ) :
    HomologicalComplex.homologyMap f n ≫ (cohomologyWeightIso L w n).inv =
      (cohomologyWeightIso K w n).inv ≫ HomologicalComplex.homologyMap ((map f w).app (w : EInt)) n := by
  apply (cancel_mono (cohomologyWeightIso L w n).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    cohomologyWeightIso_coefficient, Iso.inv_hom_id_assoc]

/-- The inverse native page chart commutes with the actual native page coefficient map. -/
@[reassoc]
theorem pageIso_inv_coefficient {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (w r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    HomologicalComplex.homologyMap f n ≫ (pageIso L w r hr pq n hn hw).inv =
      (pageIso K w r hr pq n hn hw).inv ≫
        ((ofMonicComplexDiagramMap (map_mono K w) (map_mono L w) (map f w)).spectralSequencePageMap
          skeletalPageCore r hr).f pq := by
  rw [pageIso_inv, pageIso_inv]
  simp only [Category.assoc]
  rw [cohomologyWeightIso_inv_coefficient_assoc,
    Filtered.cohomologyToPageAt_coefficient]

/-- The native page chart commutes with the actual original cochain cohomology map. -/
@[reassoc]
theorem pageIso_coefficient {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (w r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n : ℤ)
    (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    ((ofMonicComplexDiagramMap (map_mono K w) (map_mono L w) (map f w)).spectralSequencePageMap
        skeletalPageCore r hr).f pq ≫ (pageIso L w r hr pq n hn hw).hom =
      (pageIso K w r hr pq n hn hw).hom ≫ HomologicalComplex.homologyMap f n := by
  apply (cancel_epi (pageIso K w r hr pq n hn hw).inv).1
  rw [← Category.assoc, ← pageIso_inv_coefficient, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HomologicalComplex.DGCochainPairing.OneStep
