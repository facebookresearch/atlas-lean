/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexSpectralMaps
public import MathlibExt.Algebra.Homology.ResolutionProductTailZeroEdge

/-!
# The genuine zero-column edge preserves actual complex lifts

Native tail/total maps preserve the original image grade, finite-detected
quotient and genuine infinity comparison. Their constructed spectral-sequence
map therefore commutes with the original zero-column total-cohomology edge.
No expected sequence map, grade isomorphism or convergence premise is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence
open HomologicalComplex HomologicalComplex₂

universe u v uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailComplexMorphism

open ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D] [HasCountableProducts D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] (w : K ⟶ L)

local notation "τ" => (fun a : ℤ => dualResolutionTailHom w a)
local notation "T" => oppositeTotalMap w
local notation "hc" => (fun (a b : ℤ) (h : a ≤ b) => (dualResolutionTailHom_cutoff w h).symm)
local notation "hi" => (fun p : ℤ => (dualResolutionTailHom_inclusion w p).symm)

private theorem cycleDetected_naturality (p n : ℤ) :
    cycleProjection L p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
        (connecting L p n) (finiteComparison L (p + 1) (n + 1)) ≫
          detectedKernelCoefficient τ T hc hi p n =
      homologyMap (τ p) n ≫ cycleProjection K p n ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting K p n) (finiteComparison K (p + 1) (n + 1)) := by
  apply (cancel_mono (kernel.ι (inverseConnecting K p n))).1
  simp only [Category.assoc, detectedKernelCoefficient_ι, detectedKernelCoefficient_ι_assoc,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι_assoc,
    cycleProjection_ι, cycleProjection_ι_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f n) (layerCoefficient_π τ hc p)

private theorem gradeDetected_naturality (p n : ℤ) :
    gradeHom w p n ≫ gradeToFiniteDetectedQuotient K p n =
      gradeToFiniteDetectedQuotient L p n ≫ detectedQuotientCoefficient τ T hc hi p n := by
  apply (cancel_epi (factorThruImage (toTotal L p n) ≫ cokernel.π (imageStep L p n))).1
  simp only [Category.assoc, gradeHom_π_assoc, imagePieceHom_fromTail_assoc,
    gradeToFiniteDetectedQuotient_cover, gradeToFiniteDetectedQuotient_cover_assoc,
    detectedQuotientCoefficient_π_assoc]
  simpa only [Category.assoc] using (congrArg (fun f => f ≫ cokernel.π
    (incomingBoundary K p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
      (connecting K p n) (finiteComparison K (p + 1) (n + 1))))
    (cycleDetected_naturality w p n)).symm

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D]
  (hzK : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))
  (hzL : ∀ i j : ℤ, j < 0 → IsZero ((L.X i).X j))

/-- The original image-grade map preserves the genuine infinity comparison under the actual lift. -/
@[reassoc]
theorem gradeToInitialInfinity_complexMap (p q : ℤ) :
    gradeHom w p (p + q) ≫ gradeToInitialInfinity K hzK p q =
      gradeToInitialInfinity L hzL p q ≫ initialPageInfinityMap (spectralSequenceHom w) (p, q) := by
  dsimp only [gradeToInitialInfinity]
  rw [← Category.assoc, gradeDetected_naturality w p (p + q), Category.assoc,
    originalInitialInfinityDetectedIso_inv_naturality τ T hc hi hzL hzK
      (spectralSequenceHom w) (firstPageHom_naturality w) p q, ← Category.assoc]

/-- Actual finite-column bounds make the canonical infinity-grade isomorphisms
natural for the same complex lift, with no comparison isomorphism supplied as input. -/
theorem finiteColumnGradeIso_complexMap (bK bL : ℤ)
    (hK : ∀ i j : ℤ, bK ≤ j → IsZero ((K.X i).X j))
    (hL : ∀ i j : ℤ, bL ≤ j → IsZero ((L.X i).X j)) (p q : ℤ) :
    initialPageInfinityMap (spectralSequenceHom w) (p, q) ≫
        (initialInfinityGradeIsoOfUpperSupport K hzK bK hK p q).hom =
      (initialInfinityGradeIsoOfUpperSupport L hzL bL hL p q).hom ≫ gradeHom w p (p + q) := by
  apply (cancel_epi (initialInfinityGradeIsoOfUpperSupport L hzL bL hL p q).inv).1
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [initialInfinityGradeIsoOfUpperSupport_inv,
    ← gradeToInitialInfinity_complexMap_assoc w hzK hzL p q,
    ← initialInfinityGradeIsoOfUpperSupport_inv K hzK bK hK p q]
  simp only [Iso.inv_hom_id, Category.comp_id]

/-- The original zero-grade quotient commutes with the same actual total map. -/
@[reassoc]
theorem totalToZeroGrade_complexMap (q : ℤ) :
    homologyMap T q ≫ totalToZeroGrade K hzK q =
      totalToZeroGrade L hzL q ≫ gradeHom w 0 q := by
  letI := zeroTailHomology_isIso L hzL q
  apply (cancel_epi (toTotal L 0 q)).1
  have h : toTotal L 0 q ≫ homologyMap T q = homologyMap (τ 0) q ≫ toTotal K 0 q := by
    rw [toTotal, toTotal, ← homologyMap_comp, ← homologyMap_comp,
      dualResolutionTailHom_inclusion w 0]
  rw [← Category.assoc, h, Category.assoc]
  simp only [totalToZeroGrade_fromTail, totalToZeroGrade_fromTail_assoc, Category.assoc,
    gradeHom_π, gradeHom_π_assoc, imagePieceHom_fromTail, imagePieceHom_fromTail_assoc]

section CoefficientImage

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uD} [Category.{vD} E] [Abelian E] [HasCountableProducts E]
  [LocallySmall.{vD} E] [WellPowered.{vD} E] [HasWidePullbacks.{vD} E]
  [HasCoproducts.{vD} E] (F : C ⥤ E) [F.Additive]
  {P Q : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} (v : P ⟶ Q)
  [(F.op.mapBicomplexInt P).HasTotal (.down ℤ)]
  [(F.op.mapBicomplexInt Q).HasTotal (.down ℤ)]
  (hzP : ∀ i j : ℤ, j < 0 → IsZero ((P.X i).X j))
  (hzQ : ∀ i j : ℤ, j < 0 → IsZero ((Q.X i).X j))

local notation "PF" => F.op.mapBicomplexInt P
local notation "QF" => F.op.mapBicomplexInt Q
local notation "vF" => F.op.mapBicomplexIntFunctor.map v
local notation "hP" => (fun i j h => F.op.map_isZero (hzP i j h))
local notation "hQ" => (fun i j h => F.op.map_isZero (hzQ i j h))

/-- The existing total-cohomology edge commutes with the constructed native sequence map. -/
@[reassoc]
theorem zeroColumnTotalEdge_complexMap (q : ℤ) :
    homologyMap (oppositeTotalMap vF) q ≫
        ResolutionProductTailCoefficient.zeroColumnTotalEdge (F := F) P hzP q =
      ResolutionProductTailCoefficient.zeroColumnTotalEdge (F := F) Q hzQ q ≫
        ((spectralSequenceHom vF).hom 2 (by omega)).f (0, q) := by
  change homologyMap (oppositeTotalMap vF) q ≫
      (totalToZeroGrade PF hP q ≫ gradeToInitialInfinity PF hP 0 q ≫
        initialInfinityEdge PF.dualResolutionTailSpectralSequence (0, q) 1
          (zeroColumnInfinityBoundaries_isZero PF hP q)) =
    (totalToZeroGrade QF hQ q ≫ gradeToInitialInfinity QF hQ 0 q ≫
      initialInfinityEdge QF.dualResolutionTailSpectralSequence (0, q) 1
        (zeroColumnInfinityBoundaries_isZero QF hQ q)) ≫ _
  rw [← Category.assoc, totalToZeroGrade_complexMap vF hP hQ q, Category.assoc,
    gradeToInitialInfinity_complexMap_assoc vF hP hQ 0 q]
  have h := initialInfinityEdge_naturality (spectralSequenceHom vF) (0, q) 1
    (zeroColumnInfinityBoundaries_isZero QF hQ q)
    (zeroColumnInfinityBoundaries_isZero PF hP q)
  simpa only [Category.assoc] using congrArg
    (fun f => totalToZeroGrade QF hQ q ≫ gradeToInitialInfinity QF hQ 0 q ≫ f) h

end CoefficientImage

end HomologicalComplex₂.ResolutionProductTailComplexMorphism
