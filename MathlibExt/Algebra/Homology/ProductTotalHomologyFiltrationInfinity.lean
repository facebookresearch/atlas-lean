/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalTailModel
public import MathlibExt.Algebra.Homology.ProductTotalHomologyFiltration
public import MathlibExt.Algebra.Homology.ProductTotalInfinityObstruction

/-!
# The native prefix-image grade in the original genuine infinity sequence

The original tail-model isomorphism preserves the inclusion into the same
chosen unop total. Applying homology and the native image functor identifies
each original tail-homology image with the native prefix-image filtration.
The component comparisons commute with the actual filtration steps, so native
cokernel transport identifies their graded pieces at every integer cutoff.

The genuine infinity obstruction sequence therefore has the actual native
graded cokernel as its first object. Its original infinity reader and
restricted-connecting defect remain unchanged. No vanishing of the defect,
homology-limit preservation, coefficient-product preservation or upper bound
is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i j : ℤ, j < 0 → IsZero ((M.X i).X j))

local notation "K" => (M.total (.down ℤ)).unop

/-- The actual original tail-homology inclusion and its native model agree over total homology. -/
def productTotalTailHomologyOverIso (p n : ℤ) :
    Over.mk (ResolutionProductTailCommonBoundary.toTotal M p n) ≅
      (productTotalHomologyOverFunctor M hneg n).obj (p : OrderDual ℤ) :=
  Over.isoMk ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ).symm n).mapIso
    (productTotalTailModelIso M hneg p)) (by
      change HomologicalComplex.homologyMap (productTotalTailModelIso M hneg p).hom n ≫
          HomologicalComplex.homologyMap
            (kernel.ι (productTotalTailPrefixProjection M hneg p)) n =
        HomologicalComplex.homologyMap (M.dualResolutionTailInclusion p) n
      rw [← HomologicalComplex.homologyMap_comp, productTotalTailModelIso_hom_ι])

/-- The native image functor transports the original image to the actual prefix filtration. -/
def productTotalTailHomologyImageIso (p n : ℤ) :
    ResolutionProductTailCommonBoundary.imagePiece M p n ≅
      (productTotalHomologyFiltration M hneg n).obj (p : OrderDual ℤ) :=
  ((MonoOver.image : Over (K.homology n) ⥤ MonoOver (K.homology n)) ⋙
    MonoOver.forget (K.homology n) ⋙ Over.forget (K.homology n)).mapIso
      (productTotalTailHomologyOverIso M hneg p n)

/-- The image comparison retains the original inclusion into total homology. -/
@[reassoc]
theorem productTotalTailHomologyImageIso_hom_ι (p n : ℤ) :
    (productTotalTailHomologyImageIso M hneg p n).hom ≫
        (productTotalHomologyFiltration M hneg n).ι.app (p : OrderDual ℤ) =
      image.ι (ResolutionProductTailCommonBoundary.toTotal M p n) :=
  Over.w ((MonoOver.forget (K.homology n)).map
    ((MonoOver.image : Over (K.homology n) ⥤ MonoOver (K.homology n)).map
      (productTotalTailHomologyOverIso M hneg p n).hom))

/-- The inverse comparison also retains the actual prefix-image inclusion. -/
@[reassoc]
theorem productTotalTailHomologyImageIso_inv_ι (p n : ℤ) :
    (productTotalTailHomologyImageIso M hneg p n).inv ≫
        image.ι (ResolutionProductTailCommonBoundary.toTotal M p n) =
      (productTotalHomologyFiltration M hneg n).ι.app (p : OrderDual ℤ) :=
  Over.w ((MonoOver.forget (K.homology n)).map
    ((MonoOver.image : Over (K.homology n) ⥤ MonoOver (K.homology n)).map
      (productTotalTailHomologyOverIso M hneg p n).inv))

/-- The component image comparisons commute with both original and native integer steps. -/
@[reassoc]
theorem productTotalTailHomologyImageIso_step (p n : ℤ) :
    ResolutionProductTailCommonBoundary.imageStep M p n ≫
        (productTotalTailHomologyImageIso M hneg p n).hom =
      (productTotalTailHomologyImageIso M hneg (p + 1) n).hom ≫
        productTotalHomologyStep M hneg p n := by
  apply (cancel_mono ((productTotalHomologyFiltration M hneg n).ι.app
    (p : OrderDual ℤ))).1
  simp only [Category.assoc, productTotalTailHomologyImageIso_hom_ι,
    productTotalHomologyStep_comp_ι, ResolutionProductTailCommonBoundary.imageStep_ι]

/-- The original homology-image grade is the actual native graded cokernel. -/
def productTotalHomologyGradeModelIso (p n : ℤ) :
    ResolutionProductTailCommonBoundary.grade M p n ≅
      cokernel (productTotalHomologyStep M hneg p n) :=
  cokernel.mapIso (ResolutionProductTailCommonBoundary.imageStep M p n)
    (productTotalHomologyStep M hneg p n)
    (productTotalTailHomologyImageIso M hneg (p + 1) n)
    (productTotalTailHomologyImageIso M hneg p n)
    (productTotalTailHomologyImageIso_step M hneg p n)

/-- The forward grade comparison retains the original image quotient projection. -/
@[reassoc]
theorem productTotalHomologyGradeModelIso_π_hom (p n : ℤ) :
    cokernel.π (ResolutionProductTailCommonBoundary.imageStep M p n) ≫
        (productTotalHomologyGradeModelIso M hneg p n).hom =
      (productTotalTailHomologyImageIso M hneg p n).hom ≫
        cokernel.π (productTotalHomologyStep M hneg p n) := by
  simp only [productTotalHomologyGradeModelIso, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc]

/-- The inverse grade comparison retains the native filtration quotient projection. -/
@[reassoc]
theorem productTotalHomologyGradeModelIso_π_inv (p n : ℤ) :
    cokernel.π (productTotalHomologyStep M hneg p n) ≫
        (productTotalHomologyGradeModelIso M hneg p n).inv =
      (productTotalTailHomologyImageIso M hneg p n).inv ≫
        cokernel.π (ResolutionProductTailCommonBoundary.imageStep M p n) := by
  simp only [productTotalHomologyGradeModelIso, cokernel.mapIso_inv, cokernel.map,
    cokernel.π_desc]

section GenuineInfinity

variable [HasCountableProducts C] [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

open CategoryTheory.SpectralSequence ResolutionProductTailCommonBoundary

local notation "S" => M.dualResolutionTailSpectralSequence

/-- The actual native graded cokernel maps to the original genuine infinity quotient. -/
def productTotalNativeGradeToInfinity (p q : ℤ) :
    cokernel (productTotalHomologyStep M hneg p (p + q)) ⟶ initialPageInfinity S (p, q) :=
  (productTotalHomologyGradeModelIso M hneg p (p + q)).inv ≫
    productTotalGradeToInfinity M hneg p q

/-- The new domain comparison preserves the original grade-to-infinity morphism. -/
@[reassoc]
theorem productTotalHomologyGradeModelIso_hom_toInfinity (p q : ℤ) :
    (productTotalHomologyGradeModelIso M hneg p (p + q)).hom ≫
        productTotalNativeGradeToInfinity M hneg p q = productTotalGradeToInfinity M hneg p q := by
  simp only [productTotalNativeGradeToInfinity, Iso.hom_inv_id_assoc]

/-- The native quotient projection is followed by the original infinity comparison. -/
@[reassoc]
theorem productTotalNativeGradeToInfinity_π (p q : ℤ) :
    cokernel.π (productTotalHomologyStep M hneg p (p + q)) ≫
        productTotalNativeGradeToInfinity M hneg p q =
      (productTotalTailHomologyImageIso M hneg p (p + q)).inv ≫
        cokernel.π (imageStep M p (p + q)) ≫ productTotalGradeToInfinity M hneg p q := by
  rw [productTotalNativeGradeToInfinity, ← Category.assoc,
    productTotalHomologyGradeModelIso_π_inv, Category.assoc]

/-- The original infinity reader now has the actual native grade as its kernel domain. -/
def productTotalNativeInfinityObstructionSequence (p q : ℤ) : ShortComplex C :=
  ShortComplex.mk (productTotalNativeGradeToInfinity M hneg p q)
    (productTotalInfinityObstructionReader M hneg p q) (by
      dsimp only [productTotalNativeGradeToInfinity]
      rw [Category.assoc]
      change (productTotalHomologyGradeModelIso M hneg p (p + q)).inv ≫
        (productTotalInfinityObstructionSequence M hneg p q).f ≫
          (productTotalInfinityObstructionSequence M hneg p q).g = 0
      rw [(productTotalInfinityObstructionSequence M hneg p q).zero, comp_zero])

/-- Only the earned grade model comparison changes the original obstruction sequence. -/
def productTotalNativeInfinityObstructionSequenceIso (p q : ℤ) :
    productTotalNativeInfinityObstructionSequence M hneg p q ≅
      productTotalInfinityObstructionSequence M hneg p q :=
  ShortComplex.isoMk (productTotalHomologyGradeModelIso M hneg p (p + q)).symm
    (Iso.refl _) (Iso.refl _) (by
      simp only [productTotalNativeInfinityObstructionSequence, productTotalNativeGradeToInfinity,
        productTotalInfinityObstructionSequence, Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by
      simp only [productTotalNativeInfinityObstructionSequence,
        productTotalInfinityObstructionSequence, Iso.refl_hom, Category.comp_id, Category.id_comp])

theorem productTotalNativeInfinityObstructionSequence_shortExact (p q : ℤ) :
    (productTotalNativeInfinityObstructionSequence M hneg p q).ShortExact :=
  ShortComplex.shortExact_of_iso
    (productTotalNativeInfinityObstructionSequenceIso M hneg p q).symm
    (productTotalInfinityObstructionSequence_shortExact M hneg p q)

instance productTotalNativeGradeToInfinity_mono (p q : ℤ) :
    Mono (productTotalNativeGradeToInfinity M hneg p q) :=
  (productTotalNativeInfinityObstructionSequence_shortExact M hneg p q).mono_f

/-- The actual native grade is the kernel of the unchanged genuine infinity reader. -/
def productTotalNativeInfinityObstructionKernelIso (p q : ℤ) :
    cokernel (productTotalHomologyStep M hneg p (p + q)) ≅
      kernel (productTotalInfinityObstructionReader M hneg p q) :=
  (productTotalHomologyGradeModelIso M hneg p (p + q)).symm ≪≫
    productTotalInfinityObstructionKernelIso M hneg p q

@[reassoc]
theorem productTotalNativeInfinityObstructionKernelIso_hom_ι (p q : ℤ) :
    (productTotalNativeInfinityObstructionKernelIso M hneg p q).hom ≫
        kernel.ι (productTotalInfinityObstructionReader M hneg p q) =
      productTotalNativeGradeToInfinity M hneg p q := by
  simp only [productTotalNativeInfinityObstructionKernelIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, productTotalInfinityObstructionKernelIso_hom_ι,
    productTotalNativeGradeToInfinity]

/-- The restricted connecting defect is the cokernel of the actual native grade comparison. -/
def productTotalNativeInfinityObstructionCokernelIso (p q : ℤ) :
    cokernel (productTotalNativeGradeToInfinity M hneg p q) ≅
      productTotalInfinityObstruction M p q :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (productTotalNativeInfinityObstructionSequence_shortExact M hneg p q).gIsCokernel

@[reassoc]
theorem productTotalNativeInfinityObstructionCokernelIso_π_hom (p q : ℤ) :
    cokernel.π (productTotalNativeGradeToInfinity M hneg p q) ≫
        (productTotalNativeInfinityObstructionCokernelIso M hneg p q).hom =
      productTotalInfinityObstructionReader M hneg p q :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (productTotalNativeInfinityObstructionSequence_shortExact M hneg p q).gIsCokernel
    WalkingParallelPair.one

/-- The actual native-domain comparison has precisely the original connecting obstruction. -/
theorem productTotalNativeGradeToInfinity_isIso_iff (p q : ℤ) :
    IsIso (productTotalNativeGradeToInfinity M hneg p q) ↔
      kernel.ι (inverseConnecting M p (p + q)) ≫ connecting M p (p + q) = 0 :=
  (productTotalNativeInfinityObstructionSequence_shortExact M hneg p q).isIso_f_iff.trans
    ((productTotalGradeToInfinity_isIso_iff_isZero M hneg p q).symm.trans
      (productTotalGradeToInfinity_isIso_iff M hneg p q))

end GenuineInfinity

end HomologicalComplex₂
