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

public import MathlibExt.Algebra.Homology.FilteredDGPairing.OneStep
public import MathlibExt.Algebra.Homology.FilteredDGPairing.FiniteWindowCohomology

/-!
# Native page charts for one-step cochain diagrams

A one-step cochain diagram at weight `w` has zero intervals below `w`
and zero upper intervals from `w` on. The corresponding endpoint
representative is an isomorphism: its lower cycle relation and upper
boundary source are zero.

The native endpoint-padding comparison therefore gives, for every
`r≥1`, a chart from the page term at cut `w` and total degree `n` to
`Hⁿ(K)`. Its inverse is the original finite cohomology class mapped
through the actual quotient-to-page map. The complex `K` may be
unbounded, and no cohomological support or convergence premise is used.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.OneStep

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A lower interval ending below the weight is a zero cohomology object in every degree. -/
theorem lowerInterval_isZero (K : CochainComplex C ℤ) (w n a : ℤ) (ha : a < w) :
    IsZero (((ofMonicComplexDiagram (diagram K w) (map_mono K w)).H n).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt))))) := by
  let f := (diagram K w).map (homOfLE (bot_le : (⊥ : EInt) ≤ (a : EInt)))
  letI : Epi f := ⟨fun _ _ _ => (obj_low_isZero K w a ha).eq_of_src _ _⟩
  change IsZero ((cokernel f).homology n)
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map_isZero
    (isZero_cokernel_of_epi f)

/-- An upper interval beginning at or beyond the weight is a zero cohomology object in every degree. -/
theorem upperInterval_isZero (K : CochainComplex C ℤ) (w n a : ℤ) (ha : w ≤ a) :
    IsZero (((ofMonicComplexDiagram (diagram K w) (map_mono K w)).H n).obj
      (mk₁ (homOfLE (le_top : (a : EInt) ≤ ⊤)))) := by
  letI := map_high_isIso K w a ha
  change IsZero ((cokernel ((diagram K w).map
    (homOfLE (le_top : (a : EInt) ≤ ⊤)))).homology n)
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map_isZero
    (isZero_cokernel_of_epi _)

/-- The actual weight-to-total cohomology map is the one-step weight chart. -/
def cohomologyWeightIso (K : CochainComplex C ℤ) (w n : ℤ) :
    ((diagram K w).obj (w : EInt)).homology n ≅ K.homology n := by
  letI := map_high_isIso K w w le_rfl
  exact asIso (Filtered.cohomologyToTotal (diagram K w) n w)

/-- The weight chart retains the original finite-to-total cohomology map. -/
@[simp]
theorem cohomologyWeightIso_hom (K : CochainComplex C ℤ) (w n : ℤ) :
    (cohomologyWeightIso K w n).hom = Filtered.cohomologyToTotal (diagram K w) n w := rfl

/-- The endpoint chart is earned from the native lower-cycle and upper-boundary presentations. -/
def endpointIso (K : CochainComplex C ℤ) (w n : ℤ) :
    ((diagram K w).obj (w : EInt)).homology n ≅
      (ofMonicComplexDiagram (diagram K w) (map_mono K w)).stableIntervalObj n
        (show ((w - 1 : ℤ) : EInt) ≤ (w : EInt) by simp) := by
  let X := ofMonicComplexDiagram (diagram K w) (map_mono K w)
  let f := homOfLE (bot_le : (⊥ : EInt) ≤ ((w - 1 : ℤ) : EInt))
  let g := homOfLE (show ((w - 1 : ℤ) : EInt) ≤ (w : EInt) by simp)
  let h := homOfLE (le_top : (w : EInt) ≤ ⊤)
  let fg := homOfLE (bot_le : (⊥ : EInt) ≤ (w : EInt))
  letI := X.isIso_toCycles f g fg (by subsingleton) n
    (lowerInterval_isZero K w n (w - 1) (by omega))
  letI : Mono (X.πE f g h (n - 1) n (n + 1) (by omega) (by omega)) :=
    (X.cokernelSequenceCyclesE_exact f g h (n - 1) n (n + 1)
      (by omega) (by omega)).mono_g ((upperInterval_isZero K w (n - 1) w le_rfl).eq_of_src _ _)
  letI : IsIso (X.πE f g h (n - 1) n (n + 1) (by omega) (by omega)) :=
    Balanced.isIso_of_mono_of_epi _
  letI : IsIso (X.stableIntervalStepToStable n
      (show ((w - 1 : ℤ) : EInt) ≤ (w : EInt) by simp)) := by
    change IsIso (X.toCycles f g fg (by subsingleton) n ≫
      X.πE f g h (n - 1) n (n + 1) (by omega) (by omega))
    infer_instance
  exact (Filtered.bottomCohomologyIso (diagram K w) (obj_bot_isZero K w) n (w : EInt)).symm ≪≫
    asIso (X.stableIntervalStepToStable n
      (show ((w - 1 : ℤ) : EInt) ≤ (w : EInt) by simp))

/-- The endpoint chart is the original cohomology-to-endpoint class map. -/
@[reassoc (attr := simp)]
theorem endpointIso_hom (K : CochainComplex C ℤ) (w n : ℤ) :
    (endpointIso K w n).hom =
      Filtered.cohomologyToEndpointAt (diagram K w) (map_mono K w) (obj_bot_isZero K w) n w := by
  change (Filtered.bottomCohomologyIso (diagram K w) (obj_bot_isZero K w) n (w : EInt)).inv ≫
      (ofMonicComplexDiagram (diagram K w) (map_mono K w)).stableIntervalStepToStable n
        (show ((w - 1 : ℤ) : EInt) ≤ (w : EInt) by simp) = _
  apply (cancel_epi (Filtered.bottomCohomologyIso
    (diagram K w) (obj_bot_isZero K w) n (w : EInt)).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Filtered.bottomCohomologyIso_endpoint]

/-- The native one-step page term is the original complex cohomology in its total degree. -/
def pageIso (K : CochainComplex C ℤ) (w : ℤ) (r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    (((ofMonicComplexDiagram (diagram K w) (map_mono K w)).skeletalSpectralSequence).page r).X pq ≅
      K.homology n :=
  (ofMonicComplexDiagram (diagram K w) (map_mono K w)).pageEndpointIsoAt r hr pq n w hn hw
      (lowerInterval_isZero K w (n + 1) (w - r) (by omega))
      (upperInterval_isZero K w (n - 1) (w + r - 1) (by omega)) ≪≫
    (endpointIso K w n).symm ≪≫ cohomologyWeightIso K w n

/-- The page chart reads out the literal original finite cohomology-to-page representative. -/
@[reassoc]
theorem pageIso_representatives (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    (cohomologyWeightIso K w n).inv ≫
        Filtered.cohomologyToPageAt (diagram K w) (map_mono K w) r hr pq n w hn hw ≫
        (pageIso K w r hr pq n hn hw).hom = 𝟙 (K.homology n) := by
  dsimp only [pageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [Filtered.cohomologyToPageAt_endpoint_assoc, ← endpointIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]

/-- The inverse native page chart is the original cohomology class map, not a chosen page element. -/
@[reassoc]
theorem pageIso_inv (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    (pageIso K w r hr pq n hn hw).inv =
      (cohomologyWeightIso K w n).inv ≫
        Filtered.cohomologyToPageAt (diagram K w) (map_mono K w) r hr pq n w hn hw := by
  apply (cancel_mono (pageIso K w r hr pq n hn hw).hom).1
  rw [Iso.inv_hom_id, Category.assoc, pageIso_representatives]

/-- The page chart acts on original finite cohomology classes by their actual map to the total complex. -/
@[reassoc]
theorem cohomologyToPageAt_pageIso (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    Filtered.cohomologyToPageAt (diagram K w) (map_mono K w) r hr pq n w hn hw ≫
        (pageIso K w r hr pq n hn hw).hom = (cohomologyWeightIso K w n).hom := by
  apply (cancel_epi (cohomologyWeightIso K w n).inv).1
  rw [pageIso_representatives, Iso.inv_hom_id]

end HomologicalComplex.DGCochainPairing.OneStep
