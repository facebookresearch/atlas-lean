/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstDifferential
public import MathlibExt.Algebra.Homology.Embedding.NonnegativeIntNatCohomology
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt
public import Mathlib.Algebra.Homology.Additive

/-!
# The actual phase-normalized second page in the natural resolution row

The existing native second-page comparison first retains the signed integer
phase and then untwists it. Negative resolution support earns the restriction
from integer row cohomology to natural row cohomology, including degree zero.
The actual natural row is also the unop of the mapped-cell homology row.
No new spectral sequence or expected page comparison is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped ZeroObject

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]

/-- The actual integer horizontal-homology row restricted to natural resolution degree. -/
def productTotalSecondHomologyRowNat (q : ℤ) : CochainComplex C ℕ :=
  (ComplexShape.embeddingUpNat.restrictionFunctor C).obj
    (M.dualResolutionHorizontalHomologyComplex q)

/-- This reindexing preserves actual row objects and differentials; it does not commute a functor
with homology. -/
def productTotalSecondMappedCellRowNatIso (q : ℤ) :
    productTotalSecondHomologyRowNat M q ≅
      (((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℕ)).obj
        (M.flip.restriction ComplexShape.embeddingDownNatToInt)).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro _ _ _
    exact (Category.id_comp _).trans (Category.comp_id _).symm)

variable (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

/-- Negative resolution rows are zero by the original mapped support. -/
theorem productTotalSecondHomologyRow_isZero_neg (p q : ℤ) (hp : p < 0) :
    IsZero ((M.dualResolutionHorizontalHomologyComplex q).X p) := by
  change IsZero (unop ((M.flip.X p).homology q))
  exact (ShortComplex.isZero_homology_of_isZero_X₂ ((M.flip.X p).sc q)
    (hneg q p hp)).unop

theorem productTotalSecondHomologyRow_supported (q : ℤ) :
    (M.dualResolutionHorizontalHomologyComplex q).IsStrictlySupported
      ComplexShape.embeddingUpNat :=
  isStrictlySupported_embeddingUpNat_of_negative_zero _
    (fun p hp => productTotalSecondHomologyRow_isZero_neg M hneg p q hp)

/-- The SAME native second page computes the actual natural-resolution row cohomology. -/
def productTotalSecondE2HomologyRowNatIso (p : ℕ) (q : ℤ) :
    (M.dualResolutionTailSpectralSequence.page 2).X ((p : ℤ), q) ≅
      (productTotalSecondHomologyRowNat M q).homology p := by
  letI := productTotalSecondHomologyRow_supported M hneg q
  exact M.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q ≪≫
    (M.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p

/-- The map uses the original integer-phase comparison and the actual natural restriction. -/
theorem productTotalSecondE2HomologyRowNatIso_hom (p : ℕ) (q : ℤ) :
    letI := productTotalSecondHomologyRow_supported M hneg q
    (productTotalSecondE2HomologyRowNatIso M hneg p q).hom =
      (M.dualResolutionTailE2HomologyResolutionIso (p : ℤ) q).hom ≫
        ((M.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom := rfl

/-- The original signed integer phase is untwisted before the natural-degree restriction. -/
theorem productTotalSecondE2HomologyRowNatIso_phase_hom (p : ℕ) (q : ℤ) :
    letI := productTotalSecondHomologyRow_supported M hneg q
    (productTotalSecondE2HomologyRowNatIso M hneg p q).hom =
      (M.dualResolutionTailE2SignedHomologyIso (p : ℤ) q).hom ≫
        ((M.dualResolutionHorizontalHomologyComplex q).verticalIntegerSignTwistHomologyIso
          q (p : ℤ)).hom ≫
        ((M.dualResolutionHorizontalHomologyComplex q).nonnegativeIntNatHomologyIso p).hom := by
  simp only [productTotalSecondE2HomologyRowNatIso, dualResolutionTailE2HomologyResolutionIso,
    Iso.trans_hom, Category.assoc]

/-- The actual second page is zero in negative resolution degree, with no original-column bound. -/
theorem productTotalSecondE2_isZero_neg (p q : ℤ) (hp : p < 0) :
    IsZero ((M.dualResolutionTailSpectralSequence.page 2).X (p, q)) :=
  (ShortComplex.isZero_homology_of_isZero_X₂
    ((M.dualResolutionHorizontalHomologyComplex q).sc p)
    (productTotalSecondHomologyRow_isZero_neg M hneg p q hp)).of_iso
      (M.dualResolutionTailE2HomologyResolutionIso p q)

end HomologicalComplex₂
