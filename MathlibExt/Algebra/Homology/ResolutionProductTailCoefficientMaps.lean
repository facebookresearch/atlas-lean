/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailNaturality
public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelBoundaryImageQuotientNaturality
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Additive coefficient maps on resolution-product tails

A natural transformation of additive functors induces the mapped bicomplex
map and the cochain maps of all product tails and the chosen total. Their
cutoff and inclusion squares give maps of the extended filtration diagram,
its spectral sequence, and its finite-detected common-boundary quotient.
The homology-image grades retain the original total and quotient projections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.SpectralObject
open HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (K : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

local notation "KF" => ((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K
local notation "KG" => ((G.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj K

/-- The opposite coefficient transformation maps the given bicomplex in both directions. -/
def bicomplexMap : KG ⟶ KF :=
  ((NatTrans.mapHomologicalComplex (NatTrans.op α) (.down ℤ)).
    mapHomologicalComplex (.down ℤ)).app K

@[simp]
theorem bicomplexMap_f_f (q r : ℤ) :
    ((bicomplexMap K α).f q).f r = (α.app (Opposite.unop ((K.X q).X r))).op := rfl

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]

/-- The coefficient map on the same chosen product total. -/
def totalMap : KF.dualResolutionTotal ⟶ KG.dualResolutionTotal :=
  oppositeTotalMap (bicomplexMap K α)

/-- The coefficient map on every product-total tail. -/
def tailMap (p : ℤ) : KF.dualResolutionTail p ⟶ KG.dualResolutionTail p :=
  dualResolutionTailHom (bicomplexMap K α) p

@[reassoc]
theorem totalMap_projection (q r n : ℤ) (h : q + r = n) :
    (totalMap K α).f n ≫ KG.oppositeTotalProjection q r n h =
      KF.oppositeTotalProjection q r n h ≫ α.app (Opposite.unop ((K.X q).X r)) := by
  simpa only [totalMap, bicomplexMap_f_f, Quiver.Hom.unop_op] using
    oppositeTotalMap_projection (bicomplexMap K α) q r n h

@[reassoc]
theorem tailMap_projection (p q r n : ℤ) (h : q + r = n) :
    (tailMap K α p).f n ≫ KG.dualResolutionTailDegreeProjection p q r n h =
      KF.dualResolutionTailDegreeProjection p q r n h ≫ α.app (Opposite.unop ((K.X q).X r)) := by
  simpa only [tailMap, bicomplexMap_f_f, Quiver.Hom.unop_op] using
    dualResolutionTailHom_projection (bicomplexMap K α) p q r n h

@[reassoc]
theorem tailMap_cutoff (a b : ℤ) (hab : a ≤ b) :
    KF.dualResolutionTailMap a b hab ≫ tailMap K α a =
      tailMap K α b ≫ KG.dualResolutionTailMap a b hab :=
  (dualResolutionTailHom_cutoff (bicomplexMap K α) hab).symm

@[reassoc]
theorem tailMap_inclusion (p : ℤ) :
    KF.dualResolutionTailInclusion p ≫ totalMap K α =
      tailMap K α p ≫ KG.dualResolutionTailInclusion p :=
  (dualResolutionTailHom_inclusion (bicomplexMap K α) p).symm

/-- The extended filtration map keeps the total map at the top and the zero bottom. -/
def diagramMap : KF.dualResolutionTailEIntFunctor ⟶ KG.dualResolutionTailEIntFunctor where
  app i := WithBotTop.rec (𝟙 _) (fun j => tailMap K α (-j)) (totalMap K α) i
  naturality i j f := by
    have hf := leOfHom f
    induction i using WithBotTop.rec <;> induction j using WithBotTop.rec
    all_goals try simp at hf
    all_goals dsimp only [dualResolutionTailEIntFunctor, Functor.integerCoconeEIntExtension]
    all_goals first
      | exact tailMap_cutoff K α _ _ (by omega)
      | exact tailMap_inclusion K α _
      | simp only [zero_comp, comp_zero, Category.id_comp, Category.comp_id]

@[simp]
theorem diagramMap_app_coe (i : ℤ) : (diagramMap K α).app (i : EInt) = tailMap K α (-i) := rfl

@[simp]
theorem diagramMap_app_top : (diagramMap K α).app ⊤ = totalMap K α := rfl

/-- The quotient spectral-object map is induced by the actual filtration transformation. -/
def spectralObjectMap : KF.dualResolutionTailSpectralObject ⟶ KG.dualResolutionTailSpectralObject :=
  ofMonicComplexDiagramMap (fun f => KF.dualResolutionTailEIntFunctor_map_mono f)
    (fun f => KG.dualResolutionTailEIntFunctor_map_mono f) (diagramMap K α)

/-- The native spectral-sequence morphism includes the successor homology squares. -/
def spectralSequenceMap : KF.dualResolutionTailSpectralSequence ⟶ KG.dualResolutionTailSpectralSequence :=
  (spectralObjectMap K α).spectralSequenceMap coreE₁DecreasingCohomological

open ResolutionProductTailCommonBoundary

/-- The coefficient map on the adjacent layer. -/
def layerMap (p : ℤ) : layer KF p ⟶ layer KG p :=
  layerCoefficient (tailMap K α) (tailMap_cutoff K α) p

@[reassoc]
theorem layerMap_π (p : ℤ) :
    cokernel.π (KF.dualResolutionTailMap p (p + 1) (by omega)) ≫ layerMap K α p =
      tailMap K α p ≫ cokernel.π (KG.dualResolutionTailMap p (p + 1) (by omega)) :=
  layerCoefficient_π (tailMap K α) (tailMap_cutoff K α) p

variable [HasCountableProducts D]

/-- The coefficient map on the kernel detected by all finite connecting maps. -/
def detectedKernelMap (p n : ℤ) : kernel (inverseConnecting KF p n) ⟶
    kernel (inverseConnecting KG p n) :=
  detectedKernelCoefficient (tailMap K α) (totalMap K α)
    (tailMap_cutoff K α) (tailMap_inclusion K α) p n

/-- The coefficient map on the quotient by the same incoming boundary. -/
def detectedQuotientMap (p n : ℤ) : (commonBoundarySequence KF p n).X₂ ⟶
    (commonBoundarySequence KG p n).X₂ :=
  detectedQuotientCoefficient (tailMap K α) (totalMap K α)
    (tailMap_cutoff K α) (tailMap_inclusion K α) p n

@[reassoc]
theorem detectedQuotientMap_π (p n : ℤ) :
    cokernel.π (incomingBoundary KF p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
        (connecting KF p n) (finiteComparison KF (p + 1) (n + 1))) ≫
      detectedQuotientMap K α p n =
        detectedKernelMap K α p n ≫ cokernel.π
          (incomingBoundary KG p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
            (connecting KG p n) (finiteComparison KG (p + 1) (n + 1))) :=
  detectedQuotientCoefficient_π (tailMap K α) (totalMap K α)
    (tailMap_cutoff K α) (tailMap_inclusion K α) p n

@[reassoc]
theorem detectedKernelMap_ι (p n : ℤ) :
    detectedKernelMap K α p n ≫ kernel.ι (inverseConnecting KG p n) =
      kernel.ι (inverseConnecting KF p n) ≫ homologyMap (layerMap K α p) n :=
  detectedKernelCoefficient_ι (tailMap K α) (totalMap K α)
    (tailMap_cutoff K α) (tailMap_inclusion K α) p n

private theorem connecting_naturality (p n : ℤ) :
    connecting KF p n ≫ homologyMap (tailMap K α (p + 1)) (n + 1) =
      homologyMap (layerMap K α p) n ≫ connecting KG p n := by
  let φ : layerSequence KF p ⟶ layerSequence KG p :=
    { τ₁ := tailMap K α (p + 1)
      τ₂ := tailMap K α p
      τ₃ := layerMap K α p
      comm₁₂ := (tailMap_cutoff K α p (p + 1) (by omega)).symm
      comm₂₃ := (layerMap_π K α p).symm }
  exact HomologicalComplex.HomologySequence.δ_naturality φ
    (layerSequence_shortExact KF p) (layerSequence_shortExact KG p) n (n + 1) (by omega)

/-- The restricted connecting representative preserves the actual next-tail homology map. -/
@[reassoc]
theorem detectedConnecting_naturality (p n : ℤ) :
    detectedKernelMap K α p n ≫ kernel.ι (inverseConnecting KG p n) ≫ connecting KG p n =
      kernel.ι (inverseConnecting KF p n) ≫ connecting KF p n ≫
        homologyMap (tailMap K α (p + 1)) (n + 1) := by
  rw [← Category.assoc, detectedKernelMap_ι, Category.assoc, ← connecting_naturality]

open CategoryTheory.KernelBoundaryImageQuotient

/-- The map of the original homology-image filtration piece. -/
def imagePieceMap (p n : ℤ) : imagePiece KF p n ⟶ imagePiece KG p n :=
  targetImageMap (toTotal KF p n) (toTotal KG p n)
    (homologyMap (tailMap K α p) n) (homologyMap (totalMap K α) n)
    (by rw [toTotal, toTotal, ← homologyMap_comp, ← homologyMap_comp, tailMap_inclusion])

private theorem imageStep_naturality (p n : ℤ) :
    imageStep KF p n ≫ imagePieceMap K α p n =
      imagePieceMap K α (p + 1) n ≫ imageStep KG p n := by
  apply (cancel_mono (image.ι (toTotal KG p n))).1
  simp only [Category.assoc, imagePieceMap, targetImageMap_ι, targetImageMap_ι_assoc,
    imageStep_ι, imageStep_ι_assoc]

/-- The coefficient map on the homology-image grade of the chosen total. -/
def gradeMap (p n : ℤ) : grade KF p n ⟶ grade KG p n :=
  cokernel.map (imageStep KF p n) (imageStep KG p n)
    (imagePieceMap K α (p + 1) n) (imagePieceMap K α p n)
    (by exact imageStep_naturality K α p n)

@[reassoc]
theorem gradeMap_π (p n : ℤ) :
    cokernel.π (imageStep KF p n) ≫ gradeMap K α p n =
      imagePieceMap K α p n ≫ cokernel.π (imageStep KG p n) :=
  cokernel.π_desc _ _ _

/-- The grade map reads the original tail-to-total homology projection. -/
@[reassoc]
theorem gradeMap_fromOriginal (p n : ℤ) :
    (factorThruImage (toTotal KF p n) ≫ cokernel.π (imageStep KF p n)) ≫ gradeMap K α p n =
      homologyMap (tailMap K α p) n ≫
        (factorThruImage (toTotal KG p n) ≫ cokernel.π (imageStep KG p n)) := by
  have h : factorThruImage (toTotal KF p n) ≫ imagePieceMap K α p n =
      homologyMap (tailMap K α p) n ≫ factorThruImage (toTotal KG p n) := by
    exact image.factor_map (targetImageSquare (toTotal KF p n) (toTotal KG p n)
      (homologyMap (tailMap K α p) n) (homologyMap (totalMap K α) n)
      (by rw [toTotal, toTotal, ← homologyMap_comp, ← homologyMap_comp, tailMap_inclusion]))
  rw [Category.assoc, gradeMap_π, ← Category.assoc, h, Category.assoc]

private theorem cyclesDetected_naturality (p n : ℤ) :
    ResolutionProductTailCommonBoundary.cycleProjection KF p n ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting KF p n) (finiteComparison KF (p + 1) (n + 1)) ≫
            detectedKernelMap K α p n =
      homologyMap (tailMap K α p) n ≫ ResolutionProductTailCommonBoundary.cycleProjection KG p n ≫
        CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
          (connecting KG p n) (finiteComparison KG (p + 1) (n + 1)) := by
  apply (cancel_mono (kernel.ι (inverseConnecting KG p n))).1
  simp only [Category.assoc, detectedKernelMap_ι, detectedKernelMap_ι_assoc,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι_assoc,
    ResolutionProductTailCommonBoundary.cycleProjection_ι,
    ResolutionProductTailCommonBoundary.cycleProjection_ι_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f n) (layerMap_π K α p)

/-- The original homology-image grade comparison preserves arbitrary additive coefficient maps. -/
@[reassoc]
theorem gradeToDetected_naturality (p n : ℤ) :
    gradeMap K α p n ≫ gradeToFiniteDetectedQuotient KG p n =
      gradeToFiniteDetectedQuotient KF p n ≫ detectedQuotientMap K α p n := by
  apply (cancel_epi
    (factorThruImage (toTotal KF p n) ≫ cokernel.π (imageStep KF p n))).1
  simp only [Category.assoc, gradeMap_fromOriginal_assoc,
    gradeToFiniteDetectedQuotient_cover, gradeToFiniteDetectedQuotient_cover_assoc,
    detectedQuotientMap_π_assoc]
  simpa only [Category.assoc] using (congrArg (fun f => f ≫ cokernel.π
    (incomingBoundary KG p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
      (connecting KG p n) (finiteComparison KG (p + 1) (n + 1))))
    (cyclesDetected_naturality K α p n)).symm

end HomologicalComplex₂.ResolutionProductTailCoefficient
