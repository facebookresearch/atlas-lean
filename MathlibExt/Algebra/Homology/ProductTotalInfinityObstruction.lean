/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityQuotient
public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundaryGrade
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The original homology-image grade and the genuine infinity obstruction

The existing common-boundary grade isomorphism and the genuine initial-page
infinity comparison identify the first and middle objects of the original
common-boundary sequence. Its third object remains the actual
restricted-connecting defect. Thus the original chosen-total homology-image
grade maps monomorphically into genuine infinity, and its cokernel is precisely
that defect.

The two projection formulas retain the original tail-homology image projection
and the genuine Z-infinity/B-infinity quotient. The isomorphism criterion is an
equation on the actual restricted connecting morphism, not an assumed infinity
comparison. No zero defect or final convergence is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i j : ℤ, j < 0 → IsZero ((M.X i).X j))

local notation "S" => M.dualResolutionTailSpectralSequence

/-- The actual restricted-connecting defect of the original sequence. -/
abbrev productTotalInfinityObstruction (p q : ℤ) : C :=
  (commonBoundarySequence M p (p + q)).X₃

/-- The original chosen-total image grade maps into the genuine infinity quotient. -/
def productTotalGradeToInfinity (p q : ℤ) :
    grade M p (p + q) ⟶ initialPageInfinity S (p, q) :=
  gradeToFiniteDetectedQuotient M p (p + q) ≫
    (originalInitialInfinityDetectedIsoAll M hneg p q).inv

/-- Genuine infinity reads into the actual restricted-connecting defect. -/
def productTotalInfinityObstructionReader (p q : ℤ) :
    initialPageInfinity S (p, q) ⟶ productTotalInfinityObstruction M p q :=
  (originalInitialInfinityDetectedIsoAll M hneg p q).hom ≫
    (commonBoundarySequence M p (p + q)).g

/-- The original common-boundary sequence on the actual grade and genuine infinity. -/
def productTotalInfinityObstructionSequence (p q : ℤ) : ShortComplex C :=
  ShortComplex.mk (productTotalGradeToInfinity M hneg p q)
    (productTotalInfinityObstructionReader M hneg p q) (by
      dsimp only [productTotalGradeToInfinity, productTotalInfinityObstructionReader]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        gradeToFiniteDetectedQuotient_obstruction_zero])

/-- Both component comparisons are earned from the original quotient projections. -/
def productTotalInfinityObstructionSequenceIso (p q : ℤ) :
    productTotalInfinityObstructionSequence M hneg p q ≅
      commonBoundarySequence M p (p + q) :=
  ShortComplex.isoMk (cyclesQuotientGradeIso M p (p + q)).symm
    (originalInitialInfinityDetectedIsoAll M hneg p q) (Iso.refl _) (by
      simp only [productTotalInfinityObstructionSequence, productTotalGradeToInfinity,
        gradeToFiniteDetectedQuotient, gradeToCyclesQuotient_eq_inv, Iso.symm_hom,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]) (by
      simp only [productTotalInfinityObstructionSequence, productTotalInfinityObstructionReader,
        Iso.refl_hom, Category.comp_id])

theorem productTotalInfinityObstructionSequence_shortExact (p q : ℤ) :
    (productTotalInfinityObstructionSequence M hneg p q).ShortExact :=
  ShortComplex.shortExact_of_iso (productTotalInfinityObstructionSequenceIso M hneg p q).symm
    (commonBoundarySequence_shortExact M p (p + q))

instance productTotalGradeToInfinity_mono (p q : ℤ) :
    Mono (productTotalGradeToInfinity M hneg p q) :=
  (productTotalInfinityObstructionSequence_shortExact M hneg p q).mono_f

instance productTotalInfinityObstructionReader_epi (p q : ℤ) :
    Epi (productTotalInfinityObstructionReader M hneg p q) :=
  (productTotalInfinityObstructionSequence_shortExact M hneg p q).epi_g

/-- The actual original homology-image grade is the kernel of the infinity reader. -/
def productTotalInfinityObstructionKernelIso (p q : ℤ) :
    grade M p (p + q) ≅ kernel (productTotalInfinityObstructionReader M hneg p q) :=
  IsLimit.conePointUniqueUpToIso
    (productTotalInfinityObstructionSequence_shortExact M hneg p q).fIsKernel
    (kernelIsKernel _)

@[reassoc]
theorem productTotalInfinityObstructionKernelIso_hom_ι (p q : ℤ) :
    (productTotalInfinityObstructionKernelIso M hneg p q).hom ≫
        kernel.ι (productTotalInfinityObstructionReader M hneg p q) =
      productTotalGradeToInfinity M hneg p q :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (productTotalInfinityObstructionSequence_shortExact M hneg p q).fIsKernel
    (kernelIsKernel _) WalkingParallelPair.zero

/-- The computed defect is the cokernel of the original grade in genuine infinity. -/
def productTotalInfinityObstructionCokernelIso (p q : ℤ) :
    cokernel (productTotalGradeToInfinity M hneg p q) ≅
      productTotalInfinityObstruction M p q :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (productTotalInfinityObstructionSequence_shortExact M hneg p q).gIsCokernel

@[reassoc]
theorem productTotalInfinityObstructionCokernelIso_π_hom (p q : ℤ) :
    cokernel.π (productTotalGradeToInfinity M hneg p q) ≫
        (productTotalInfinityObstructionCokernelIso M hneg p q).hom =
      productTotalInfinityObstructionReader M hneg p q :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (productTotalInfinityObstructionSequence_shortExact M hneg p q).gIsCokernel
    WalkingParallelPair.one

/-- The comparison is invertible exactly when its computed defect vanishes. -/
theorem productTotalGradeToInfinity_isIso_iff_isZero (p q : ℤ) :
    IsIso (productTotalGradeToInfinity M hneg p q) ↔
      IsZero (productTotalInfinityObstruction M p q) :=
  (productTotalInfinityObstructionSequence_shortExact M hneg p q).isIso_f_iff

/-- The obstruction criterion uses the original restricted connecting morphism. -/
theorem productTotalGradeToInfinity_isIso_iff (p q : ℤ) :
    IsIso (productTotalGradeToInfinity M hneg p q) ↔
      kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) = 0 :=
  (productTotalInfinityObstructionSequence_shortExact M hneg p q).isIso_f_iff.trans
    ((commonBoundarySequence_shortExact M p (p + q)).isIso_f_iff.symm.trans
      (commonBoundarySequence_f_isIso_iff M p (p + q)))

/-- The grade comparison retains the original image projection from tail homology. -/
@[reassoc]
theorem productTotalGradeToInfinity_cover (p q : ℤ) :
    factorThruImage (toTotal M p (p + q)) ≫ cokernel.π (imageStep M p (p + q)) ≫
        productTotalGradeToInfinity M hneg p q =
      cycleProjection M p (p + q) ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
        (connecting M p (p + q)) (finiteComparison M (p + 1) (p + q + 1)) ≫
        cokernel.π (incomingBoundary M p (p + q) ≫
          CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
            (connecting M p (p + q)) (finiteComparison M (p + 1) (p + q + 1))) ≫
        (originalInitialInfinityDetectedIsoAll M hneg p q).inv := by
  simpa only [productTotalGradeToInfinity, Category.assoc] using
    congrArg (fun f => f ≫ (originalInitialInfinityDetectedIsoAll M hneg p q).inv)
      (gradeToFiniteDetectedQuotient_cover M p (p + q))

/-- The reader retains the genuine B-infinity quotient and original Z-infinity arrow. -/
@[reassoc]
theorem productTotalInfinityObstructionReader_π (p q : ℤ) :
    cokernel.π (Subobject.ofLE (initialPageBoundariesInfinity S (p, q))
        (initialPageCyclesInfinity S (p, q))
        (initialPageBoundariesInfinity_le_cycles S (p, q))) ≫
        productTotalInfinityObstructionReader M hneg p q =
      originalInitialInfinityCycleMap M p q ≫ cokernel.π
        (incomingBoundary M p (p + q) ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting M p (p + q)) (finiteComparison M (p + 1) (p + q + 1))) ≫
        (commonBoundarySequence M p (p + q)).g := by
  rw [productTotalInfinityObstructionReader, ← Category.assoc,
    originalInitialInfinityDetectedIsoAll_π, Category.assoc]

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
