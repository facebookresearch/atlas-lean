/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject
public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.PageBoundaryImage

/-!
# The actual full-endpoint cycle and boundary maps

The zero-to-tail intervals retain the original product tails.
Their native interval sequence compares with the physical first-layer
tail sequence through actual cokernel isomorphisms. The connecting
maps therefore identify the full-endpoint cycle object with the actual
image of full-tail cohomology in first-layer cohomology.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The original bottom-to-cut map of interval quotients is the
physical adjacent tail map under both actual zero-endpoint isos. -/
theorem dualResolutionBottomIntervalComplexIso_adjacent (p : ℤ) :
    (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).map
      (homMk₁ (𝟙 (⊥ : EInt))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        (by cat_disch)) ≫ (K.dualResolutionTailBottomIntervalComplexIso p).hom =
    (K.dualResolutionTailBottomIntervalComplexIso (p + 1)).hom ≫
      K.dualResolutionTailMap p (p + 1) (by omega) := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailEIntFunctor.map
    (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))))).1
  rw [← Category.assoc, intervalQuotientFunctor_π_map,
    Category.assoc, K.dualResolutionTailBottomIntervalComplexIso_π,
    ← Category.assoc, K.dualResolutionTailBottomIntervalComplexIso_π]
  exact K.dualResolutionTailNegCutIso_map p (p + 1) (by omega)

/-- The actual native bottom/adjacent interval sequence is the
original physical first-layer short complex, with both tail maps and
the same adjacent quotient retained. -/
def dualResolutionBottomAdjacentIntervalSequenceIso (p : ℤ) :
    intervalQuotientSequence K.dualResolutionTailEIntFunctor
      (mk₂ (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))) ≅
      K.dualResolutionTailFirstLayerShortComplex p :=
  ShortComplex.isoMk
    (K.dualResolutionTailBottomIntervalComplexIso (p + 1))
    (K.dualResolutionTailBottomIntervalComplexIso p)
    (K.dualResolutionTailIntervalComplexIso p (p + 1) (by omega))
    (by
      simp only [intervalQuotientSequence, dualResolutionTailFirstLayerShortComplex,
        ShortComplex.cokernelSequence]
      exact (K.dualResolutionBottomIntervalComplexIso_adjacent p).symm)
    (by
      apply (cancel_epi (cokernel.π (K.dualResolutionTailEIntFunctor.map
        (homOfLE (show (⊥ : EInt) ≤ ((-p : ℤ) : EInt) from bot_le))))).1
      simp only [Category.assoc, intervalQuotientSequence, cokernel.map,
        cokernel.π_desc, Category.comp_id,
        K.dualResolutionTailIntervalComplexIso_π,
        K.dualResolutionTailBottomIntervalComplexIso_π])

/-- The full-endpoint native connecting map is the actual first-
layer tail connecting map under the original cohomology comparisons. -/
theorem dualResolutionBottomAdjacentConnecting (p n : ℤ) :
    K.dualResolutionTailSpectralObject.δ
      (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
      n (n + 1) rfl ≫
        (K.dualResolutionTailBottomIntervalHomologyIso (p + 1) (n + 1)).hom =
    (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom ≫
      K.dualResolutionTailFirstLayerConnecting p n := by
  let e := K.dualResolutionBottomAdjacentIntervalSequenceIso p
  have hS := intervalQuotientSequence_shortExact K.dualResolutionTailEIntFunctor
    (fun f => K.dualResolutionTailEIntFunctor_map_mono f)
    (mk₂ (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)))
  have hT : (K.dualResolutionTailFirstLayerShortComplex p).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := K.dualResolutionTailMap_mono p (p + 1) (by omega)
      epi_g := inferInstance }
  simpa only [dualResolutionTailSpectralObject, ofMonicComplexDiagram_δ,
    dualResolutionTailFirstLayerConnecting, dualResolutionBottomAdjacentIntervalSequenceIso,
    dualResolutionTailBottomIntervalHomologyIso, dualResolutionTailIntervalHomologyIso] using
    HomologicalComplex.HomologySequence.δ_naturality e.hom hS hT n (n + 1) rfl

/-- The native full-left cycle object is the actual kernel of the
physical outgoing first-layer connecting map. Its inclusion remains
the original first-layer cohomology map. -/
def dualResolutionFullLeftCyclesIsoPhysicalKernel (p n : ℤ) :
    K.dualResolutionTailSpectralObject.cycles
      (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)) n ≅
        kernel (K.dualResolutionTailFirstLayerConnecting p n) := by
  let X := K.dualResolutionTailSpectralObject
  let f := homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le)
  let g := homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let δ := X.δ f g n (n + 1) rfl
  let e₁ := K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)
  let e₂ := K.dualResolutionTailBottomIntervalHomologyIso (p + 1) (n + 1)
  let eK := kernel.mapIso δ (K.dualResolutionTailFirstLayerConnecting p n) e₁ e₂
    (K.dualResolutionBottomAdjacentConnecting p n)
  exact eK

@[reassoc]
theorem dualResolutionFullLeftCyclesIsoPhysicalKernel_ι (p n : ℤ) :
    (K.dualResolutionFullLeftCyclesIsoPhysicalKernel p n).hom ≫
        kernel.ι (K.dualResolutionTailFirstLayerConnecting p n) =
      K.dualResolutionTailSpectralObject.iCycles
        (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)) n ≫
          (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom := by
  simp only [dualResolutionFullLeftCyclesIsoPhysicalKernel, kernel.mapIso_hom,
    kernel.map_ι, CategoryTheory.Abelian.SpectralObject.iCycles]

/-- The full-left native cycle object is the actual full-tail
cohomology image in the first layer, through the physical LES. -/
def dualResolutionFullLeftCyclesIsoImage (p n : ℤ) :
    K.dualResolutionTailSpectralObject.cycles
      (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)) n ≅
        image (HomologicalComplex.homologyMap
          (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) :=
  K.dualResolutionFullLeftCyclesIsoPhysicalKernel p n ≪≫
    (K.dualResolutionTailFirstLayerImageKernelIso p n).symm

@[reassoc]
theorem dualResolutionFullLeftCyclesIsoImage_ι (p n : ℤ) :
    (K.dualResolutionFullLeftCyclesIsoImage p n).hom ≫
        image.ι (HomologicalComplex.homologyMap
          (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) =
      K.dualResolutionTailSpectralObject.iCycles
        (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)) n ≫
          (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom := by
  let e := K.dualResolutionTailFirstLayerImageKernelIso p n
  have h := K.dualResolutionTailFirstLayerImageKernelIso_inclusion p n
  simp only [dualResolutionFullLeftCyclesIsoImage, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.comp_id,
    K.dualResolutionFullLeftCyclesIsoPhysicalKernel_ι]

/-- The full-endpoint page is a quotient of the actual full-tail
image by the original incoming full-total boundary kernel. -/
def dualResolutionFullImageToEndpointPage (p n : ℤ) :
    image (HomologicalComplex.homologyMap
      (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) ⟶
        K.dualResolutionTailSpectralObject.stableIntervalObj n
          (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp) :=
  (K.dualResolutionFullLeftCyclesIsoImage p n).inv ≫
    K.dualResolutionTailSpectralObject.πE
      (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
      (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top))
      (n - 1) n (n + 1) (by omega) rfl

/-- The actual quotient map to graded total cohomology, obtained
through the original full-endpoint page/graded comparison. -/
def dualResolutionFullImageToGraded (p n : ℤ) :
    image (HomologicalComplex.homologyMap
      (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) ⟶
        K.dualResolutionTailHomologyGraded p n :=
  K.dualResolutionFullImageToEndpointPage p n ≫
    (K.dualResolutionFullIntervalTailHomologyGradedIso p n).hom

theorem dualResolutionFullImageToGraded_epi (p n : ℤ) :
    Epi (K.dualResolutionFullImageToGraded p n) := by
  dsimp only [dualResolutionFullImageToGraded, dualResolutionFullImageToEndpointPage]
  infer_instance

/-- The actual full-total boundary object is the kernel of the
computed full-tail-image quotient to graded cohomology. -/
def dualResolutionFullTotalBoundary (p n : ℤ) : D :=
  kernel (K.dualResolutionFullImageToGraded p n)

/-- Its original inclusion into first-layer cohomology factors
through the actual full-tail image. -/
def dualResolutionFullTotalBoundaryInFirstLayer (p n : ℤ) :
    K.dualResolutionFullTotalBoundary p n ⟶
      (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology n :=
  kernel.ι (K.dualResolutionFullImageToGraded p n) ≫
    image.ι (HomologicalComplex.homologyMap
      (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n)

/-- The full-total boundary kernel is transported from the kernel
of the native full-endpoint page projection through the actual cycle-
image and page-graded isomorphisms. -/
def dualResolutionFullTotalBoundaryIsoNativeKernel (p n : ℤ) :
    K.dualResolutionFullTotalBoundary p n ≅
      kernel (K.dualResolutionTailSpectralObject.πE
        (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
        (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
        (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top))
        (n - 1) n (n + 1) (by omega) rfl) :=
  kernel.mapIso (K.dualResolutionFullImageToGraded p n)
    (K.dualResolutionTailSpectralObject.πE
      (homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le))
      (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
      (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top))
      (n - 1) n (n + 1) (by omega) rfl)
    (K.dualResolutionFullLeftCyclesIsoImage p n).symm
    (K.dualResolutionFullIntervalTailHomologyGradedIso p n).symm
    (by simp only [dualResolutionFullImageToGraded,
      dualResolutionFullImageToEndpointPage, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])

/-- The physical full-total boundary subobject is the image of
the ORIGINAL incoming connecting map from the cut-to-top interval,
transported to the fixed first-layer cohomology object. -/
theorem dualResolutionFullTotalBoundarySubobject_eq_incoming_image (p n : ℤ) :
    Subobject.mk (K.dualResolutionFullTotalBoundaryInFirstLayer p n) =
      (Subobject.map (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom).obj
        (Subobject.mk (image.ι (K.dualResolutionTailSpectralObject.δ
          (homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
          (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top))
          (n - 1) n (by omega)))) := by
  let X := K.dualResolutionTailSpectralObject
  let f := homOfLE (show (⊥ : EInt) ≤ ((-(p + 1) : ℤ) : EInt) from bot_le)
  let g := homOfLE (show ((-(p + 1) : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)
  rw [← X.pageBoundarySubobject_eq_connecting_image f g h (n - 1) n (n + 1) (by omega) rfl]
  rw [Subobject.map_mk]
  apply Subobject.mk_eq_mk_of_comm _ _ (K.dualResolutionFullTotalBoundaryIsoNativeKernel p n)
  simp only [dualResolutionFullTotalBoundaryInFirstLayer,
    dualResolutionFullTotalBoundaryIsoNativeKernel, kernel.mapIso_hom,
    kernel.map_ι_assoc, Category.assoc]
  rw [← K.dualResolutionFullLeftCyclesIsoImage_ι, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end HomologicalComplex₂
