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

public import MathlibExt.Algebra.Homology.SpectralObject.NativeSuccessorChains
public import MathlibExt.Algebra.Homology.FilteredDGPairing.OneStepPageProduct

/-!
# The actual native successor in one-step cohomology charts

The original one-step cochain diagram earns the current and next
endpoint bounds. Its actual native homology successor therefore agrees
with the endpoint comparison and preserves the original cohomology
chart on every page.

The inverse-chart computation expresses the native successor on the
actual original cohomology classes. The complex may be unbounded.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex.DGCochainPairing.OneStep

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual one-step cochain diagram earns the omitted-interval bounds at every native width. -/
def endpointPageBounds (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (hw : w = -pq.1) :
    PageEndpointBounds (ofMonicComplexDiagram (diagram K w) (map_mono K w))
      (pq.1 + pq.2) (-pq.1) r := by
  subst w
  exact ⟨lowerInterval_isZero K (-pq.1) (pq.1 + pq.2 + 1) (-pq.1 - r) (by omega),
    upperInterval_isZero K (-pq.1) (pq.1 + pq.2 - 1) (-pq.1 + r - 1) (by omega)⟩

/-- The actual native successor preserves the original one-step cohomology chart. -/
@[reassoc]
theorem nativeSuccessor_pageIso (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    ((ofMonicComplexDiagram (diagram K w) (map_mono K w)).nativeSuccessorIso r hr pq
        (endpointPageBounds K w r hr pq hw)
        (endpointPageBounds K w (r + 1) (by omega) pq hw)).hom ≫
        (pageIso K w (r + 1) (by omega) pq n hn hw).hom =
      (pageIso K w r hr pq n hn hw).hom := by
  subst n w
  dsimp only [pageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [CategoryTheory.Abelian.SpectralObject.nativeSuccessorIso_endpoint_assoc]

/-- Original cohomology classes give the same successor image in the actual inverse native page charts. -/
@[reassoc]
theorem pageIso_inv_nativeSuccessor (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    (pageIso K w r hr pq n hn hw).inv ≫
        ((ofMonicComplexDiagram (diagram K w) (map_mono K w)).nativeSuccessorIso r hr pq
          (endpointPageBounds K w r hr pq hw)
          (endpointPageBounds K w (r + 1) (by omega) pq hw)).hom =
      (pageIso K w (r + 1) (by omega) pq n hn hw).inv := by
  apply (cancel_mono (pageIso K w (r + 1) (by omega) pq n hn hw).hom).1
  rw [Category.assoc, nativeSuccessor_pageIso, Iso.inv_hom_id, Iso.inv_hom_id]

/-- The actual native homology projection and successor recover the original one-step page chart on cycles. -/
@[reassoc]
theorem iCycles_homology_successor_pageIso (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) :
    let X := ofMonicComplexDiagram (diagram K w) (map_mono K w)
    ((X.skeletalSpectralSequence).page r).homologyπ pq ≫
        ((X.skeletalSpectralSequence).iso r (r + 1) pq rfl hr).hom ≫
        (pageIso K w (r + 1) (by omega) pq n hn hw).hom =
      ((X.skeletalSpectralSequence).page r).iCycles pq ≫ (pageIso K w r hr pq n hn hw).hom := by
  dsimp only
  rw [← CategoryTheory.Abelian.SpectralObject.iCycles_nativeSuccessorIso_assoc
    (ofMonicComplexDiagram (diagram K w) (map_mono K w)) r hr pq
    (endpointPageBounds K w r hr pq hw) (endpointPageBounds K w (r + 1) (by omega) pq hw)]
  rw [nativeSuccessor_pageIso]

/-- The actual finite native successor composite preserves the original one-step cohomology chart. -/
@[reassoc]
theorem nativeChain_pageIso (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) (N : ℕ) :
    ((ofMonicComplexDiagram (diagram K w) (map_mono K w)).nativeSuccessorChainIso r hr pq N
        (fun j hj => endpointPageBounds K w (r + (j : ℤ)) (by omega) pq hw)).hom ≫
        (pageIso K w (r + (N : ℤ)) (by omega) pq n hn hw).hom =
      (pageIso K w r hr pq n hn hw).hom := by
  rw [CategoryTheory.Abelian.SpectralObject.nativeSuccessorChainIso_eq_stabilizedPageIso]
  subst n w
  dsimp only [stabilizedPageIso, pageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Original cohomology classes are preserved by the actual finite native successor composite. -/
@[reassoc]
theorem pageIso_inv_nativeChain (K : CochainComplex C ℤ) (w r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n : ℤ) (hn : n = pq.1 + pq.2) (hw : w = -pq.1) (N : ℕ) :
    (pageIso K w r hr pq n hn hw).inv ≫
        ((ofMonicComplexDiagram (diagram K w) (map_mono K w)).nativeSuccessorChainIso r hr pq N
          (fun j hj => endpointPageBounds K w (r + (j : ℤ)) (by omega) pq hw)).hom =
      (pageIso K w (r + (N : ℤ)) (by omega) pq n hn hw).inv := by
  apply (cancel_mono (pageIso K w (r + (N : ℤ)) (by omega) pq n hn hw).hom).1
  rw [Category.assoc, nativeChain_pageIso, Iso.inv_hom_id, Iso.inv_hom_id]

end HomologicalComplex.DGCochainPairing.OneStep
