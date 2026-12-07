/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPageVerticalHomology
public import MathlibExt.Algebra.Homology.PartialTotalSpectralSequenceNaturality
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomology

/-!
# Naturality of partial-total page transitions

The explicit first-to-second-page coordinate is the native spectral-sequence
homology isomorphism. Its coefficient square therefore follows from the
native spectral-sequence morphism. Restriction to a fixed vertical degree
also preserves the original homology maps, including the boundary at
horizontal degree zero.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The explicit page transition is the homology isomorphism of the same native sequence. -/
lemma partialTotalSpectralSequencePageOneTwoIso_eq
    (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ)) (p q : ℕ) :
    B.partialTotalSpectralSequencePageOneTwoIso p q =
      (B.partialTotalSpectralObject.spectralSequence core).iso 1 2 (p, q) := by
  let χ := B.partialTotalFirstPageChoice
  let η := χ.pageTransitionIndex p q
  change χ.pageOneTwoIso p q =
    (B.partialTotalSpectralObject.spectralSequence core).iso 1 2 (p, q)
  exact (B.partialTotalSpectralObject.spectralSequence_iso core
    1 2 χ.pageOneToTwo χ.pageOneBound η.pqPrev (p, q) η.pqNext η.hpq η.hpq'
    η.i₀' η.i₀ η.i₁ η.i₂ η.i₃ η.i₃'
    η.hi₀' η.hi₀ η.hi₁ η.hi₂ η.hi₃ η.hi₃'
    η.n₀ η.n₁ η.n₂ η.hn η.hn₁ η.hn₂).symm

/-- The native first-to-second-page transition preserves a bicomplex map. -/
@[reassoc]
lemma partialTotalSpectralSequencePageOneTwoIso_naturality (φ : B ⟶ B') (p q : ℕ) :
    HomologicalComplex.homologyMap ((partialTotalSpectralSequenceMap φ).hom 1) (p, q) ≫
        (B'.partialTotalSpectralSequencePageOneTwoIso p q).hom =
      (B.partialTotalSpectralSequencePageOneTwoIso p q).hom ≫
        ((partialTotalSpectralSequenceMap φ).hom 2).f (p, q) := by
  rw [partialTotalSpectralSequencePageOneTwoIso_eq,
    partialTotalSpectralSequencePageOneTwoIso_eq]
  exact (partialTotalSpectralSequenceMap φ).comm 1 2 (p, q)

/-- Inverse page coordinates preserve the same native page maps. -/
@[reassoc]
lemma partialTotalSpectralSequencePageOneTwoIso_inv_naturality (φ : B ⟶ B') (p q : ℕ) :
    ((partialTotalSpectralSequenceMap φ).hom 2).f (p, q) ≫
        (B'.partialTotalSpectralSequencePageOneTwoIso p q).inv =
      (B.partialTotalSpectralSequencePageOneTwoIso p q).inv ≫
        HomologicalComplex.homologyMap ((partialTotalSpectralSequenceMap φ).hom 1) (p, q) := by
  have h := congrArg (fun a =>
      (B.partialTotalSpectralSequencePageOneTwoIso p q).inv ≫ a ≫
        (B'.partialTotalSpectralSequencePageOneTwoIso p q).inv)
    (partialTotalSpectralSequencePageOneTwoIso_naturality φ p q)
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc,
    Category.comp_id] using h.symm

/-- The fixed-row homology comparison commutes with the actual first-page map. -/
@[reassoc]
lemma partialTotalFirstPageRowRestrictionHomologyIso_naturality
    (φ : B ⟶ B') (p q : ℕ) :
    HomologicalComplex.homologyMap
        (HomologicalComplex.restrictionMap ((partialTotalSpectralSequenceMap φ).hom 1)
          (partialTotalFirstPageRowEmbedding q)) p ≫
        (B'.partialTotalFirstPageRowRestrictionHomologyIso p q).hom =
      (B.partialTotalFirstPageRowRestrictionHomologyIso p q).hom ≫
        HomologicalComplex.homologyMap ((partialTotalSpectralSequenceMap φ).hom 1) (p, q) := by
  let χ := B.partialTotalFirstPageChoice
  let ρ := χ.restrictionIndex p q
  exact HomologicalComplex.restrictionHomologyIsoAt_hom_naturality
    (partialTotalFirstPageRowEmbedding q) ((partialTotalSpectralSequenceMap φ).hom 1)
    p ρ.hPrev ρ.hNext

/-- The inverse fixed-row comparison preserves the actual first-page homology map. -/
@[reassoc]
lemma partialTotalFirstPageRowRestrictionHomologyIso_inv_naturality
    (φ : B ⟶ B') (p q : ℕ) :
    HomologicalComplex.homologyMap ((partialTotalSpectralSequenceMap φ).hom 1) (p, q) ≫
        (B'.partialTotalFirstPageRowRestrictionHomologyIso p q).inv =
      (B.partialTotalFirstPageRowRestrictionHomologyIso p q).inv ≫
        HomologicalComplex.homologyMap
          (HomologicalComplex.restrictionMap ((partialTotalSpectralSequenceMap φ).hom 1)
            (partialTotalFirstPageRowEmbedding q)) p := by
  let χ := B.partialTotalFirstPageChoice
  let ρ := χ.restrictionIndex p q
  exact HomologicalComplex.restrictionHomologyIsoAt_inv_naturality
    (partialTotalFirstPageRowEmbedding q) ((partialTotalSpectralSequenceMap φ).hom 1)
    p ρ.hPrev ρ.hNext

end HomologicalComplex₂
