/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityQuotient
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageInfinityMap

/-!
# Naturality of the infinity detected-quotient comparison

Compatible maps of tail and total complexes induce maps of the layers,
prefixes and finite quotients. The connecting and product-projection squares
give maps of the detected kernels and their common-boundary quotients.
The infinity comparison intertwines these maps whenever the first-page
comparison square commutes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence HomologicalComplex

universe u v

namespace HomologicalComplex₂.ResolutionProductTailCommonBoundary

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)]
  (τ : ∀ p : ℤ, K.dualResolutionTail p ⟶ L.dualResolutionTail p)
  (T : K.dualResolutionTotal ⟶ L.dualResolutionTotal)
  (hcut : ∀ a b : ℤ, ∀ h : a ≤ b,
    K.dualResolutionTailMap a b h ≫ τ a = τ b ≫ L.dualResolutionTailMap a b h)
  (hinc : ∀ p : ℤ, K.dualResolutionTailInclusion p ≫ T = τ p ≫ L.dualResolutionTailInclusion p)

/-- The layer map induced by the two adjacent tail maps. -/
def layerCoefficient (p : ℤ) : layer K p ⟶ layer L p :=
  cokernel.map _ _ (τ (p + 1)) (τ p) (hcut p (p + 1) (by omega))

@[reassoc]
theorem layerCoefficient_π (p : ℤ) :
    cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega)) ≫ layerCoefficient τ hcut p =
      τ p ≫ cokernel.π (L.dualResolutionTailMap p (p + 1) (by omega)) :=
  cokernel.π_desc _ _ _

private def prefixCoefficient (p : ℤ) : prefix K p ⟶ prefix L p :=
  cokernel.map _ _ (τ p) T (hinc p)

private def layerSequenceCoefficient (p : ℤ) : layerSequence K p ⟶ layerSequence L p where
  τ₁ := τ (p + 1)
  τ₂ := τ p
  τ₃ := layerCoefficient τ hcut p
  comm₁₂ := (hcut p (p + 1) (by omega)).symm
  comm₂₃ := by simp only [layerCoefficient, layerSequence, ShortComplex.cokernelSequence,
    cokernel.map, cokernel.π_desc]

private def prefixSequenceCoefficient (p : ℤ) : prefixSequence K p ⟶ prefixSequence L p where
  τ₁ := τ p
  τ₂ := T
  τ₃ := prefixCoefficient τ T hinc p
  comm₁₂ := (hinc p).symm
  comm₂₃ := by simp only [prefixCoefficient, prefixSequence, ShortComplex.cokernelSequence,
    cokernel.map, cokernel.π_desc]

private def finiteCoefficient (p : ℤ) (r : ℕ) : finiteQuotient K p r ⟶ finiteQuotient L p r :=
  cokernel.map _ _ (τ (p + 1 + (r : ℤ))) (τ p) (hcut p (p + 1 + (r : ℤ)) (by omega))

variable [HasCountableProducts D]

private def finiteProductCoefficient (p n : ℤ) :
    (∏ᶜ fun r : ℕ => (finiteQuotient K p r).homology n) ⟶
      ∏ᶜ fun r : ℕ => (finiteQuotient L p r).homology n :=
  Pi.lift (fun r => Pi.π (fun s : ℕ => (finiteQuotient K p s).homology n) r ≫
    homologyMap (finiteCoefficient τ hcut p r) n)

include hcut hinc

private theorem connecting_coefficient (p n : ℤ) :
    connecting K p n ≫ homologyMap (τ (p + 1)) (n + 1) =
      homologyMap (layerCoefficient τ hcut p) n ≫ connecting L p n :=
  HomologicalComplex.HomologySequence.δ_naturality (layerSequenceCoefficient τ hcut p)
    (layerSequence_shortExact K p) (layerSequence_shortExact L p) n (n + 1) (by omega)

private theorem finiteComparison_coefficient (p n : ℤ) :
    finiteComparison K p n ≫ finiteProductCoefficient τ hcut p n =
      homologyMap (τ p) n ≫ finiteComparison L p n := by
  apply Pi.hom_ext
  intro r
  simp only [finiteProductCoefficient, Category.assoc, Pi.lift_comp_π,
    finiteComparison_π, finiteComparison_π_assoc]
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun f => homologyMap f n) (cokernel.π_desc _ _ _)

private theorem inverseConnecting_coefficient (p n : ℤ) :
    inverseConnecting K p n ≫ finiteProductCoefficient τ hcut (p + 1) (n + 1) =
      homologyMap (layerCoefficient τ hcut p) n ≫ inverseConnecting L p n := by
  rw [inverseConnecting, inverseConnecting, Category.assoc,
    finiteComparison_coefficient τ T hcut hinc (p + 1) (n + 1), ← Category.assoc,
    connecting_coefficient τ T hcut hinc p n, Category.assoc]

/-- The coefficient map on the detected connecting kernels. -/
def detectedKernelCoefficient (p n : ℤ) : kernel (inverseConnecting K p n) ⟶
    kernel (inverseConnecting L p n) := by
  exact kernel.map _ _ (homologyMap (layerCoefficient τ hcut p) n)
    (finiteProductCoefficient τ hcut (p + 1) (n + 1))
    (inverseConnecting_coefficient τ T hcut hinc p n)

@[reassoc]
theorem detectedKernelCoefficient_ι (p n : ℤ) :
    detectedKernelCoefficient τ T hcut hinc p n ≫ kernel.ι (inverseConnecting L p n) =
      kernel.ι (inverseConnecting K p n) ≫ homologyMap (layerCoefficient τ hcut p) n :=
  kernel.lift_ι _ _ _

private theorem detectedBoundary_coefficient (p n : ℤ) :
    (incomingBoundary K p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
        (connecting K p n) (finiteComparison K (p + 1) (n + 1))) ≫
      detectedKernelCoefficient τ T hcut hinc p n =
        homologyMap (prefixCoefficient τ T hinc p) (n - 1) ≫ incomingBoundary L p n ≫
          CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
            (connecting L p n) (finiteComparison L (p + 1) (n + 1)) := by
  apply (cancel_mono (kernel.ι (inverseConnecting L p n))).1
  simp only [Category.assoc, detectedKernelCoefficient, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι_assoc]
  have h := congrArg (fun a => a ≫ kernel.ι (connecting L p n))
    (incomingBoundary_naturality K L p n (prefixSequenceCoefficient τ T hinc p)
      (layerSequenceCoefficient τ hcut p) rfl)
  simpa only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    prefixSequenceCoefficient, layerSequenceCoefficient] using h

/-- The common-boundary quotient map induced by the cochain coefficient maps. -/
def detectedQuotientCoefficient (p n : ℤ) : (commonBoundarySequence K p n).X₂ ⟶
    (commonBoundarySequence L p n).X₂ := by
  exact cokernel.map _ _ (homologyMap (prefixCoefficient τ T hinc p) (n - 1))
    (detectedKernelCoefficient τ T hcut hinc p n)
    (detectedBoundary_coefficient τ T hcut hinc p n)

@[reassoc]
theorem detectedQuotientCoefficient_π (p n : ℤ) :
    cokernel.π (incomingBoundary K p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
        (connecting K p n) (finiteComparison K (p + 1) (n + 1))) ≫
      detectedQuotientCoefficient τ T hcut hinc p n =
        detectedKernelCoefficient τ T hcut hinc p n ≫ cokernel.π
          (incomingBoundary L p n ≫ CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
            (connecting L p n) (finiteComparison L (p + 1) (n + 1))) :=
  cokernel.π_desc _ _ _

variable [LocallySmall.{v} D] [WellPowered.{v} D]
  [HasWidePullbacks.{v} D] [HasCoproducts.{v} D]

variable (hzK : ∀ i j : ℤ, j < 0 → IsZero ((K.X i).X j))
  (hzL : ∀ i j : ℤ, j < 0 → IsZero ((L.X i).X j))
  (φ : K.dualResolutionTailSpectralSequence ⟶ L.dualResolutionTailSpectralSequence)
  (hfirst : ∀ p q : ℤ,
    (φ.hom 1 le_rfl).f (p, q) ≫ (finiteStageFirstLayerIso L p q).hom =
      (finiteStageFirstLayerIso K p q).hom ≫ homologyMap (layerCoefficient τ hcut p) (p + q))

include hfirst

private theorem cycleCoefficient_naturality (p q : ℤ) :
    initialPageCyclesInfinityMap φ (p, q) ≫ originalInitialInfinityCycleMap L p q =
      originalInitialInfinityCycleMap K p q ≫ detectedKernelCoefficient τ T hcut hinc p (p + q) := by
  apply (cancel_mono (kernel.ι (inverseConnecting L p (p + q)))).1
  simp only [Category.assoc, originalInitialInfinityCycleMap_ι,
    detectedKernelCoefficient_ι,
    originalInitialInfinityCycleMap_ι_assoc]
  rw [← Category.assoc, initialPageCyclesInfinityMap_arrow, Category.assoc, hfirst]

/-- The infinity comparison intertwines compatible cochain and spectral-sequence maps. -/
@[reassoc]
theorem originalInitialInfinityDetectedIso_naturality (p q : ℤ) :
    initialPageInfinityMap φ (p, q) ≫ (originalInitialInfinityDetectedIsoAll L hzL p q).hom =
      (originalInitialInfinityDetectedIsoAll K hzK p q).hom ≫
        detectedQuotientCoefficient τ T hcut hinc p (p + q) := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE
    (initialPageBoundariesInfinity K.dualResolutionTailSpectralSequence (p, q))
    (initialPageCyclesInfinity K.dualResolutionTailSpectralSequence (p, q))
    (initialPageBoundariesInfinity_le_cycles K.dualResolutionTailSpectralSequence (p, q))))).1
  simp only [Category.assoc, initialPageInfinityMap_π, initialPageInfinityMap_π_assoc,
    originalInitialInfinityDetectedIsoAll_π, originalInitialInfinityDetectedIsoAll_π_assoc,
    detectedQuotientCoefficient_π_assoc]
  rw [← Category.assoc, cycleCoefficient_naturality τ T hcut hinc φ hfirst, Category.assoc]

/-- The inverse comparison preserves the same coefficient maps. -/
@[reassoc]
theorem originalInitialInfinityDetectedIso_inv_naturality (p q : ℤ) :
    detectedQuotientCoefficient τ T hcut hinc p (p + q) ≫
        (originalInitialInfinityDetectedIsoAll L hzL p q).inv =
      (originalInitialInfinityDetectedIsoAll K hzK p q).inv ≫ initialPageInfinityMap φ (p, q) := by
  apply (cancel_mono (originalInitialInfinityDetectedIsoAll L hzL p q).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [originalInitialInfinityDetectedIso_naturality τ T hcut hinc hzK hzL φ hfirst,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HomologicalComplex₂.ResolutionProductTailCommonBoundary
