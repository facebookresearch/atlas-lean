/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Surjectivity on homology modulo target boundaries

Let S and T be short complexes with homology in a preadditive category.
A map from S to T is epic on homology exactly when its map on cycles,
together with the original target boundary map, covers the target cycles.

The criterion does not require the cycle map itself to be epic. It applies
to the short complexes computing exact-couple homology and to every degree
of a map between complexes, including the interval complexes of a filtration.
The object, morphism and complex-index universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
  [HasBinaryBiproduct S.cycles T.X₁]

/-- The original source-cycle map and target boundary map jointly cover cycles. -/
def homologyCycleBoundaryCover (φ : S ⟶ T) : S.cycles ⊞ T.X₁ ⟶ T.cycles :=
  biprod.desc (cyclesMap φ) T.toCycles

/-- The first summand retains the actual induced map on cycles. -/
@[reassoc (attr := simp)]
theorem inl_homologyCycleBoundaryCover (φ : S ⟶ T) :
    biprod.inl ≫ homologyCycleBoundaryCover φ = cyclesMap φ :=
  biprod.inl_desc _ _

/-- The second summand retains the original target boundary map. -/
@[reassoc (attr := simp)]
theorem inr_homologyCycleBoundaryCover (φ : S ⟶ T) :
    biprod.inr ≫ homologyCycleBoundaryCover φ = T.toCycles :=
  biprod.inr_desc _ _

/-- A map is epic on homology exactly when source cycles and target boundaries
jointly cover all target cycles. Only existence of homology and this binary
biproduct is required; no abelian-category or exact-row assumption is used. -/
theorem epi_homologyMap_iff_epi_cycleBoundaryCover (φ : S ⟶ T) :
    Epi (homologyMap φ) ↔ Epi (homologyCycleBoundaryCover φ) := by
  constructor
  · intro h
    letI := h
    apply Preadditive.epi_of_cancel_zero
    intro A a ha
    have hcycles : cyclesMap φ ≫ a = 0 := by
      have h' := (biprod.inl : S.cycles ⟶ S.cycles ⊞ T.X₁) ≫= ha
      simpa only [inl_homologyCycleBoundaryCover_assoc, comp_zero] using h'
    have hboundaries : T.toCycles ≫ a = 0 := by
      have h' := (biprod.inr : T.X₁ ⟶ S.cycles ⊞ T.X₁) ≫= ha
      simpa only [inr_homologyCycleBoundaryCover_assoc, comp_zero] using h'
    let b := T.descHomology a hboundaries
    have hb : T.homologyπ ≫ b = a := T.π_descHomology a hboundaries
    have hmap : homologyMap φ ≫ b = 0 := by
      apply (cancel_epi S.homologyπ).1
      rw [comp_zero, ← Category.assoc, homologyπ_naturality,
        Category.assoc, hb, hcycles]
    have hb0 : b = 0 := by
      apply (cancel_epi (homologyMap φ)).1
      simpa only [comp_zero] using hmap
    rw [← hb, hb0, comp_zero]
  · intro h
    letI := h
    apply Preadditive.epi_of_cancel_zero
    intro A a ha
    have hcycles : cyclesMap φ ≫ T.homologyπ ≫ a = 0 := by
      rw [← Category.assoc, ← homologyπ_naturality, Category.assoc, ha, comp_zero]
    have hboundaries : T.toCycles ≫ T.homologyπ ≫ a = 0 := by
      rw [← Category.assoc, T.toCycles_comp_homologyπ, zero_comp]
    have hcover : homologyCycleBoundaryCover φ ≫ (T.homologyπ ≫ a) = 0 := by
      apply biprod.hom_ext'
      · simpa only [inl_homologyCycleBoundaryCover_assoc, comp_zero] using hcycles
      · simpa only [inr_homologyCycleBoundaryCover_assoc, comp_zero] using hboundaries
    have hπ : T.homologyπ ≫ a = 0 := by
      apply (cancel_epi (homologyCycleBoundaryCover φ)).1
      simpa only [comp_zero] using hcover
    apply (cancel_epi T.homologyπ).1
    simpa only [comp_zero] using hπ

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex C c}
  (φ : K ⟶ L) (i : ι) [K.HasHomology i] [L.HasHomology i]
  [HasBinaryBiproduct (K.sc i).cycles (L.sc i).X₁]

/-- In any complex shape and degree, surjectivity on homology is equivalent to
coverage by the actual source cycles together with the target boundaries. -/
theorem epi_homologyMap_iff_epi_cycleBoundaryCover :
    Epi (homologyMap φ i) ↔
      Epi (ShortComplex.homologyCycleBoundaryCover
        ((shortComplexFunctor C c i).map φ)) :=
  ShortComplex.epi_homologyMap_iff_epi_cycleBoundaryCover
    ((shortComplexFunctor C c i).map φ)

end HomologicalComplex
