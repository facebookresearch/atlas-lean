/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityQuotient
public import MathlibExt.Algebra.Homology.ResolutionProductTailGradedObstruction

/-!
# The genuine infinity page and the original total-homology grade

For an integer resolution bicomplex with zero negative resolution columns,
the genuine initial-page infinity quotient belongs to the short exact sequence
from the homology-image grade of the chosen product total to the image of the
restricted connecting map. All integers `p,q` are allowed and `n=p+q` is the
original total degree. The native cohomological differential has bidegree
`(r,1-r)`; neither a sign change nor a replacement of the total is used.

The grade comparison is an isomorphism exactly when the original first-layer
connecting map vanishes on the kernel detected by all finite next-tail
quotients. This is a characterization of the constructed map, with its original
quotient projections retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D] [HasCountableProducts D]
  [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]
  (hz : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))

local notation "S" => K.dualResolutionTailSpectralSequence

/-- The original total-homology grade maps to the genuine infinity quotient
through the earned detected-cycle quotient identification. -/
def gradeToInitialInfinity (p q : ℤ) : grade K p (p + q) ⟶ initialPageInfinity S (p, q) :=
  gradeToFiniteDetectedQuotient K p (p + q) ≫
    (originalInitialInfinityDetectedIsoAll K hz p q).inv

/-- The obstruction quotient of the genuine infinity page has target the
image of the original restricted first-layer connecting map. -/
def initialInfinityObstruction (p q : ℤ) : initialPageInfinity S (p, q) ⟶
    image (restrictedConnecting K p (p + q)) :=
  (originalInitialInfinityDetectedIsoAll K hz p q).hom ≫
    (gradedObstructionSequence K p (p + q)).g

/-- The native sequence from the original total-homology grade through the
genuine infinity term to its restricted connecting image. -/
def initialInfinityGradeSequence (p q : ℤ) : ShortComplex D :=
  ShortComplex.mk (gradeToInitialInfinity K hz p q) (initialInfinityObstruction K hz p q)
    (by
      simp only [gradeToInitialInfinity, initialInfinityObstruction,
        Category.assoc, Iso.inv_hom_id_assoc]
      exact (gradedObstructionSequence K p (p + q)).zero)

/-- The actual detected-cycle infinity identification transports the
existing graded obstruction sequence, preserving its end objects. -/
def initialInfinityGradeSequenceIso (p q : ℤ) :
    gradedObstructionSequence K p (p + q) ≅ initialInfinityGradeSequence K hz p q :=
  ShortComplex.isoMk (Iso.refl _) (originalInitialInfinityDetectedIsoAll K hz p q).symm
    (Iso.refl _)
    (by simp only [initialInfinityGradeSequence, gradeToInitialInfinity,
      Iso.refl_hom, Iso.symm_hom, Category.id_comp])
    (by simp only [initialInfinityGradeSequence, initialInfinityObstruction,
      Iso.symm_hom, Iso.refl_hom, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id])

/-- The genuine infinity-grade sequence is short exact without a vanishing
hypothesis on the restricted connecting map. -/
theorem initialInfinityGradeSequence_shortExact (p q : ℤ) :
    (initialInfinityGradeSequence K hz p q).ShortExact :=
  ShortComplex.shortExact_of_iso (initialInfinityGradeSequenceIso K hz p q)
    (gradedObstructionSequence_shortExact K p (p + q))

/-- The original homology-image grade injects into the genuine infinity page. -/
instance gradeToInitialInfinity_mono (p q : ℤ) : Mono (gradeToInitialInfinity K hz p q) :=
  (initialInfinityGradeSequence_shortExact K hz p q).mono_f

/-- The infinity page maps epimorphically to its actual restricted connecting image. -/
instance initialInfinityObstruction_epi (p q : ℤ) : Epi (initialInfinityObstruction K hz p q) :=
  (initialInfinityGradeSequence_shortExact K hz p q).epi_g

/-- The original grade projection retains the physical tail-cycle and
detected-kernel quotient maps after the genuine infinity comparison. -/
@[reassoc]
theorem gradeToInitialInfinity_cover (p q : ℤ) :
    factorThruImage (toTotal K p (p + q)) ≫ cokernel.π (imageStep K p (p + q)) ≫
      gradeToInitialInfinity K hz p q ≫
        (originalInitialInfinityDetectedIsoAll K hz p q).hom =
      cycleProjection K p (p + q) ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting K p (p + q)) (finiteComparison K (p + 1) (p + q + 1)) ≫
        cokernel.π (incomingBoundary K p (p + q) ≫
          CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
            (connecting K p (p + q)) (finiteComparison K (p + 1) (p + q + 1))) := by
  simp only [gradeToInitialInfinity, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact gradeToFiniteDetectedQuotient_cover K p (p + q)

/-- The infinity obstruction quotient followed by the original image and
kernel inclusions reads the same first-layer connecting map. -/
@[reassoc]
theorem initialInfinityObstruction_originalConnecting (p q : ℤ) :
    cokernel.π (incomingBoundary K p (p + q) ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting K p (p + q)) (finiteComparison K (p + 1) (p + q + 1))) ≫
      (originalInitialInfinityDetectedIsoAll K hz p q).inv ≫
        initialInfinityObstruction K hz p q ≫ image.ι (restrictedConnecting K p (p + q)) ≫
          kernel.ι (finiteComparison K (p + 1) (p + q + 1)) =
      kernel.ι (inverseConnecting K p (p + q)) ≫ connecting K p (p + q) := by
  simp only [initialInfinityObstruction, Category.assoc, Iso.inv_hom_id_assoc]
  exact gradedObstructionSequence_π_g_originalConnecting K p (p + q)

/-- The constructed grade comparison is an isomorphism exactly when the
original connecting map kills the actual finite-detected cycle kernel. -/
theorem gradeToInitialInfinity_isIso_iff (p q : ℤ) :
    IsIso (gradeToInitialInfinity K hz p q) ↔
      kernel.ι (inverseConnecting K p (p + q)) ≫ connecting K p (p + q) = 0 := by
  have hf : gradeToInitialInfinity K hz p q ≫
      (originalInitialInfinityDetectedIsoAll K hz p q).hom =
        gradeToFiniteDetectedQuotient K p (p + q) := by
    simp only [gradeToInitialInfinity, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  constructor
  · intro h
    letI : IsIso (gradeToInitialInfinity K hz p q) := h
    haveI : IsIso (gradeToFiniteDetectedQuotient K p (p + q)) := by
      rw [← hf]
      infer_instance
    exact (gradeToFiniteDetectedQuotient_isIso_iff K p (p + q)).mp inferInstance
  · intro h
    letI : IsIso (gradeToFiniteDetectedQuotient K p (p + q)) :=
      (gradeToFiniteDetectedQuotient_isIso_iff K p (p + q)).mpr h
    dsimp only [gradeToInitialInfinity]
    infer_instance

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
