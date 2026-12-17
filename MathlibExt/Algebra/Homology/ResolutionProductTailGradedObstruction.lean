/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCommonBoundaryGrade

/-!
# The homology grade and its restricted connecting obstruction

The common-boundary grade isomorphism transports the
kernel-composition short exact sequence to the homology-image
grade of the chosen total. Its last term is the image of the restricted
connecting map into the kernel of the finite-quotient comparison.

The first map is the grade comparison. Both its quotient
projection and the obstruction inclusion retain the connecting
map. Identifying the middle object with the genuine infinity page is
a further statement; the restricted connecting image is not assumed zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D] [HasCountableProducts D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- The restricted connecting map lands in the kernel
of the finite next-tail comparison. -/
abbrev restrictedConnecting (p n : ℤ) :=
  CategoryTheory.KernelCompositeBoundaryQuotient.connecting
    (connecting K p n) (finiteComparison K (p + 1) (n + 1))

/-- The grade comparison with its restricted-connecting image. -/
def gradedObstructionSequence (p n : ℤ) : ShortComplex D :=
  ShortComplex.mk (gradeToFiniteDetectedQuotient K p n)
    ((commonBoundarySequence K p n).g ≫
      (CategoryTheory.KernelCompositeBoundaryQuotient.obstructionImageIso
        (connecting K p n) (finiteComparison K (p + 1) (n + 1))).hom)
    (by rw [← Category.assoc, gradeToFiniteDetectedQuotient_obstruction_zero, zero_comp])

/-- The sequence is transported through the proved grade and
restricted-connecting image isomorphisms. -/
def gradedObstructionSequenceIso (p n : ℤ) :
    gradedObstructionSequence K p n ≅ commonBoundarySequence K p n :=
  ShortComplex.isoMk (asIso (gradeToCyclesQuotient K p n)) (Iso.refl _)
    (CategoryTheory.KernelCompositeBoundaryQuotient.obstructionImageIso
      (connecting K p n) (finiteComparison K (p + 1) (n + 1))).symm
    (by simp only [gradedObstructionSequence, Iso.refl_hom, Category.comp_id,
      gradeToFiniteDetectedQuotient])
    (by simp only [gradedObstructionSequence, Iso.refl_hom, Iso.symm_hom,
      Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])

theorem gradedObstructionSequence_shortExact (p n : ℤ) :
    (gradedObstructionSequence K p n).ShortExact :=
  ShortComplex.shortExact_of_iso (gradedObstructionSequenceIso K p n).symm
    (commonBoundarySequence_shortExact K p n)

/-- The grade comparison is monic, with no vanishing premise. -/
instance gradeToFiniteDetectedQuotient_mono (p n : ℤ) :
    Mono (gradeToFiniteDetectedQuotient K p n) :=
  (gradedObstructionSequence_shortExact K p n).mono_f

/-- The obstruction quotient reads the restricted connecting map. -/
@[reassoc]
theorem gradedObstructionSequence_π_g_ι (p n : ℤ) :
    cokernel.π (incomingBoundary K p n ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting K p n) (finiteComparison K (p + 1) (n + 1))) ≫
      (gradedObstructionSequence K p n).g ≫
        image.ι (restrictedConnecting K p n) = restrictedConnecting K p n := by
  dsimp only [gradedObstructionSequence]
  simp only [Category.assoc,
    CategoryTheory.KernelCompositeBoundaryQuotient.obstructionImageIso_hom_ι]
  exact CategoryTheory.KernelCompositeBoundaryQuotient.sequence_π_g_obstructionInclusion
    (connecting K p n) (finiteComparison K (p + 1) (n + 1)) (incomingBoundary K p n)

/-- After the kernel inclusion, the quotient is the original
first-layer connecting morphism on the detected cycle kernel. -/
@[reassoc]
theorem gradedObstructionSequence_π_g_originalConnecting (p n : ℤ) :
    cokernel.π (incomingBoundary K p n ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting K p n) (finiteComparison K (p + 1) (n + 1))) ≫
      (gradedObstructionSequence K p n).g ≫ image.ι (restrictedConnecting K p n) ≫
        kernel.ι (finiteComparison K (p + 1) (n + 1)) =
      kernel.ι (inverseConnecting K p n) ≫ connecting K p n := by
  rw [gradedObstructionSequence_π_g_ι_assoc]
  exact CategoryTheory.KernelCompositeBoundaryQuotient.connecting_ι
    (connecting K p n) (finiteComparison K (p + 1) (n + 1))

/-- The grade comparison is an isomorphism precisely when the
connecting map vanishes on the finite-detected cycle kernel. -/
theorem gradeToFiniteDetectedQuotient_isIso_iff (p n : ℤ) :
    IsIso (gradeToFiniteDetectedQuotient K p n) ↔
      kernel.ι (inverseConnecting K p n) ≫ connecting K p n = 0 := by
  refine Iff.trans ?_ (commonBoundarySequence_f_isIso_iff K p n)
  constructor
  · intro h
    letI : IsIso (gradeToCyclesQuotient K p n ≫ (commonBoundarySequence K p n).f) := h
    have hf : inv (gradeToCyclesQuotient K p n) ≫
        (gradeToCyclesQuotient K p n ≫ (commonBoundarySequence K p n).f) =
        (commonBoundarySequence K p n).f := by
      rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [← hf]
    infer_instance
  · intro h
    letI : IsIso (commonBoundarySequence K p n).f := h
    dsimp only [gradeToFiniteDetectedQuotient]
    infer_instance

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
