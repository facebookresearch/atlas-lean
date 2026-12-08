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

public import MathlibExt.Algebra.Homology.SpectralObject.MixedWindowEndpoints

/-!
# Earned cycle and homology projection isomorphisms at stabilized terms

The native page cycle chart is the mixed window `(r+1,r)` and the
native homology chart is the next window `(r+1,r+1)`. The actual lower
and upper window maps preserve their endpoint charts.

Consequently both the native cycle inclusion and the native homology
projection are isomorphisms when the current and next page satisfy
their original omitted-interval bounds. Their homomorphisms remain
exactly the native maps; no invertibility premise is added.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- The native page cycle chart followed by the earned mixed-width endpoint chart. -/
def pageCyclesEndpointIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).cycles pq ≅
      X.stableIntervalObj (pq.1 + pq.2)
        (show ((-pq.1 - 1 : ℤ) : EInt) ≤ ((-pq.1 : ℤ) : EInt) by simp) :=
  X.pageCyclesWindowIso r hr pq ≪≫
    X.windowEndpointIso (pq.1 + pq.2) (-pq.1) (r + 1) r (by omega) hr bn.lower br.upper

/-- The native page homology chart followed by the earned next-window endpoint chart. -/
def pageHomologyEndpointIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).homology pq ≅
      X.stableIntervalObj (pq.1 + pq.2)
        (show ((-pq.1 - 1 : ℤ) : EInt) ≤ ((-pq.1 : ℤ) : EInt) by simp) :=
  X.pageHomologyWindowIso r hr pq ≪≫
    X.windowEndpointIso (pq.1 + pq.2) (-pq.1) (r + 1) (r + 1)
      (by omega) (by omega) bn.lower bn.upper

/-- The actual native cycle inclusion retains the mixed-width endpoint comparison. -/
@[reassoc]
theorem page_iCycles_endpoint (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).iCycles pq ≫
        (X.pageEndpointIsoAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper).hom =
      (X.pageCyclesEndpointIso r hr pq br bn).hom := by
  dsimp only [pageEndpointIsoAt, pageWindowIsoAt, pageCyclesEndpointIso, Iso.trans_hom]
  rw [← Category.assoc, X.pageCyclesWindowIso_i_page, Category.assoc,
    X.windowMap_endpoint (pq.1 + pq.2) (-pq.1) (r + 1) r r r
      (by omega) hr hr hr (by omega) le_rfl bn.lower br.upper br.lower br.upper]

/-- The actual native homology projection retains the same mixed-width endpoint comparison. -/
@[reassoc]
theorem page_homologyπ_endpoint (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).homologyπ pq ≫
        (X.pageHomologyEndpointIso r hr pq bn).hom =
      (X.pageCyclesEndpointIso r hr pq br bn).hom := by
  dsimp only [pageHomologyEndpointIso, pageCyclesEndpointIso, Iso.trans_hom]
  rw [← Category.assoc, X.pageHomologyWindowIso_π, Category.assoc,
    X.windowMap_endpoint (pq.1 + pq.2) (-pq.1) (r + 1) r (r + 1) (r + 1)
      (by omega) hr (by omega) (by omega) le_rfl (by omega)
      bn.lower br.upper bn.lower bn.upper]

/-- The cycle inclusion isomorphism earned from the two actual endpoint charts. -/
def pageCycleInclusionIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).cycles pq ≅ ((X.skeletalSpectralSequence).page r).X pq :=
  X.pageCyclesEndpointIso r hr pq br bn ≪≫
    (X.pageEndpointIsoAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper).symm

/-- The earned cycle inclusion isomorphism has exactly the native cycle inclusion as its homomorphism. -/
@[reassoc]
theorem pageCycleInclusionIso_hom (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (X.pageCycleInclusionIso r hr pq br bn).hom = ((X.skeletalSpectralSequence).page r).iCycles pq := by
  apply (cancel_mono (X.pageEndpointIsoAt r hr pq
    (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper).hom).1
  simp only [pageCycleInclusionIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [X.page_iCycles_endpoint]

/-- Native cycle inclusion is invertible from the actual current/next omitted-interval bounds. -/
theorem page_iCycles_isIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    IsIso (((X.skeletalSpectralSequence).page r).iCycles pq) := by
  rw [← X.pageCycleInclusionIso_hom r hr pq br bn]
  infer_instance

/-- The homology projection isomorphism earned from the mixed and next endpoint charts. -/
def pageHomologyProjectionIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).cycles pq ≅ ((X.skeletalSpectralSequence).page r).homology pq :=
  X.pageCyclesEndpointIso r hr pq br bn ≪≫ (X.pageHomologyEndpointIso r hr pq bn).symm

/-- The earned homology projection isomorphism has exactly the native class projection as its homomorphism. -/
@[reassoc]
theorem pageHomologyProjectionIso_hom (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (X.pageHomologyProjectionIso r hr pq br bn).hom =
      ((X.skeletalSpectralSequence).page r).homologyπ pq := by
  apply (cancel_mono (X.pageHomologyEndpointIso r hr pq bn).hom).1
  simp only [pageHomologyProjectionIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [X.page_homologyπ_endpoint]

/-- Native homology projection is invertible from the actual current/next omitted-interval bounds. -/
theorem page_homologyπ_isIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    IsIso (((X.skeletalSpectralSequence).page r).homologyπ pq) := by
  rw [← X.pageHomologyProjectionIso_hom r hr pq br bn]
  infer_instance

end CategoryTheory.Abelian.SpectralObject
