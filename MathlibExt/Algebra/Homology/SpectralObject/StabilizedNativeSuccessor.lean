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

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedPageCycles

/-!
# Identification with the actual native homology successor

At a stabilized term, invert the earned native cycle inclusion, apply
the native homology projection, then use the spectral sequence's
original homology-to-next-page isomorphism. This gives a term
isomorphism from page `r` to page `r+1`.

Its homomorphism is exactly that composite of the native maps. The
native homology window chart and the mixed-window endpoint equations
identify it with the endpoint-derived stabilized-term comparison.
Neither the successor equation nor invertibility of the two native
projections is supplied as an assumption.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- The original native homology successor retains the earned next endpoint chart. -/
@[reassoc]
theorem pageHomologyEndpointIso_successor (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).iso r (r + 1) pq rfl hr).hom ≫
        (X.pageEndpointIsoAt (r + 1) (by omega) pq (pq.1 + pq.2) (-pq.1) rfl rfl
          bn.lower bn.upper).hom =
      (X.pageHomologyEndpointIso r hr pq bn).hom := by
  dsimp only [pageEndpointIsoAt, pageWindowIsoAt, pageHomologyEndpointIso, Iso.trans_hom]
  rw [← Category.assoc, X.pageHomologyWindowIso_successor]

/-- The term successor built from the earned native cycle inverse, projection and original homology successor. -/
def nativeSuccessorIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).X pq ≅ ((X.skeletalSpectralSequence).page (r + 1)).X pq :=
  (X.pageCycleInclusionIso r hr pq br bn).symm ≪≫
    X.pageHomologyProjectionIso r hr pq br bn ≪≫ (X.skeletalSpectralSequence).iso r (r + 1) pq rfl hr

/-- The homomorphism uses the actual native homology projection and successor isomorphism. -/
@[reassoc]
theorem nativeSuccessorIso_hom (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (X.nativeSuccessorIso r hr pq br bn).hom =
      (X.pageCycleInclusionIso r hr pq br bn).inv ≫
        ((X.skeletalSpectralSequence).page r).homologyπ pq ≫
        ((X.skeletalSpectralSequence).iso r (r + 1) pq rfl hr).hom := by
  simp only [nativeSuccessorIso, Iso.trans_hom, Iso.symm_hom,
    pageHomologyProjectionIso_hom, Category.assoc]

/-- The actual native cycle inclusion followed by the term successor is the native homology-to-successor map. -/
@[reassoc]
theorem iCycles_nativeSuccessorIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).iCycles pq ≫ (X.nativeSuccessorIso r hr pq br bn).hom =
      ((X.skeletalSpectralSequence).page r).homologyπ pq ≫
        ((X.skeletalSpectralSequence).iso r (r + 1) pq rfl hr).hom := by
  rw [← X.pageCycleInclusionIso_hom r hr pq br bn, X.nativeSuccessorIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The actual native successor term isomorphism equals the endpoint-derived comparison. -/
theorem nativeSuccessorIso_eq_stabilizedPageIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    X.nativeSuccessorIso r hr pq br bn =
      X.stabilizedPageIso r (r + 1) hr (by omega) pq (pq.1 + pq.2) (-pq.1) rfl rfl br bn := by
  apply Iso.ext
  apply (cancel_mono (X.pageEndpointIsoAt (r + 1) (by omega) pq
    (pq.1 + pq.2) (-pq.1) rfl rfl bn.lower bn.upper).hom).1
  apply (cancel_epi (X.pageCycleInclusionIso r hr pq br bn).hom).1
  dsimp only [nativeSuccessorIso, stabilizedPageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [X.pageHomologyProjectionIso_hom, X.pageHomologyEndpointIso_successor,
    X.page_homologyπ_endpoint, X.pageCycleInclusionIso_hom, X.page_iCycles_endpoint]

/-- The actual native successor preserves the endpoint chart under the original current/next bounds. -/
@[reassoc]
theorem nativeSuccessorIso_endpoint (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (X.nativeSuccessorIso r hr pq br bn).hom ≫
        (X.pageEndpointIsoAt (r + 1) (by omega) pq (pq.1 + pq.2) (-pq.1) rfl rfl
          bn.lower bn.upper).hom =
      (X.pageEndpointIsoAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper).hom := by
  rw [X.nativeSuccessorIso_eq_stabilizedPageIso]
  simp only [stabilizedPageIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Original bottom-to-cut representatives commute with the actual native homology successor. -/
@[reassoc]
theorem endpointStepToPageAt_nativeSuccessor (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    X.endpointStepToPageAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl ≫
        (X.nativeSuccessorIso r hr pq br bn).hom =
      X.endpointStepToPageAt (r + 1) (by omega) pq (pq.1 + pq.2) (-pq.1) rfl rfl := by
  rw [X.nativeSuccessorIso_eq_stabilizedPageIso]
  exact X.endpointStepToPageAt_stabilized r (r + 1) hr (by omega) pq
    (pq.1 + pq.2) (-pq.1) rfl rfl br bn

end CategoryTheory.Abelian.SpectralObject
