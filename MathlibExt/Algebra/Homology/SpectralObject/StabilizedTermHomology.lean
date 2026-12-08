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

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedSuccessorNaturality

/-!
# The actual page-term to page-homology comparison

Invert the earned native cycle inclusion and apply the native class
projection. This gives a canonical term-to-homology isomorphism under
the original current/next endpoint bounds. Its equation on native
cycles is the original class projection, and its composite with the
spectral sequence's homology successor is the actual term successor.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- The actual term-to-homology comparison from the earned native cycle and projection maps. -/
def termHomologyIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).X pq ≅ ((X.skeletalSpectralSequence).page r).homology pq :=
  (X.pageCycleInclusionIso r hr pq br bn).symm ≪≫ X.pageHomologyProjectionIso r hr pq br bn

/-- The term-to-homology homomorphism uses the original native class projection. -/
@[reassoc]
theorem termHomologyIso_hom (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (X.termHomologyIso r hr pq br bn).hom =
      (X.pageCycleInclusionIso r hr pq br bn).inv ≫ ((X.skeletalSpectralSequence).page r).homologyπ pq := by
  simp only [termHomologyIso, Iso.trans_hom, Iso.symm_hom, pageHomologyProjectionIso_hom]

/-- The native cycle inclusion followed by the term-to-homology map is the native projection. -/
@[reassoc]
theorem iCycles_termHomologyIso (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    ((X.skeletalSpectralSequence).page r).iCycles pq ≫ (X.termHomologyIso r hr pq br bn).hom =
      ((X.skeletalSpectralSequence).page r).homologyπ pq := by
  rw [← X.pageCycleInclusionIso_hom r hr pq br bn, X.termHomologyIso_hom]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The native homology endpoint chart identifies the actual term-to-homology map with the term chart. -/
@[reassoc]
theorem termHomologyIso_endpoint (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (X.termHomologyIso r hr pq br bn).hom ≫ (X.pageHomologyEndpointIso r hr pq bn).hom =
      (X.pageEndpointIsoAt r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl br.lower br.upper).hom := by
  apply (cancel_epi (X.pageCycleInclusionIso r hr pq br bn).hom).1
  simp only [Category.assoc, X.pageCycleInclusionIso_hom,
    X.iCycles_termHomologyIso_assoc, X.page_homologyπ_endpoint, X.page_iCycles_endpoint]

/-- Composing the actual term-to-homology comparison with the native successor gives the term successor. -/
theorem termHomologyIso_successor (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (br : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bn : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1)) :
    X.termHomologyIso r hr pq br bn ≪≫ (X.skeletalSpectralSequence).iso r (r + 1) pq rfl hr =
      X.nativeSuccessorIso r hr pq br bn := by
  apply Iso.ext
  simp only [termHomologyIso, nativeSuccessorIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]

/-- The actual native term-to-homology comparison is natural in original spectral-object coefficient maps. -/
@[reassoc]
theorem Hom.termHomologyIso_naturality {X Y : SpectralObject C EInt} (φ : X ⟶ Y)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (brX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bnX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1))
    (brY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) r)
    (bnY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f pq ≫ (Y.termHomologyIso r hr pq brY bnY).hom =
      (X.termHomologyIso r hr pq brX bnX).hom ≫
        HomologicalComplex.homologyMap (φ.spectralSequencePageMap skeletalPageCore r hr) pq := by
  apply (cancel_mono (Y.pageHomologyEndpointIso r hr pq bnY).hom).1
  rw [Category.assoc, Y.termHomologyIso_endpoint,
    φ.pageEndpointIsoAt_naturality r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl
      brX.lower brX.upper brY.lower brY.upper,
    Category.assoc, φ.pageHomologyEndpointIso_naturality r hr pq brX bnX brY bnY,
    ← Category.assoc, X.termHomologyIso_endpoint]

end CategoryTheory.Abelian.SpectralObject
