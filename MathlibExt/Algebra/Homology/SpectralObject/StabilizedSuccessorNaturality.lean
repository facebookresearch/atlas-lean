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

public import MathlibExt.Algebra.Homology.SpectralObject.StabilizedNativeSuccessor

/-!
# Coefficient-map naturality of the actual native successor comparison

The original native page map acts on page cycles and homology. Its
cycle inclusion and class-projection equations give naturality of the
earned endpoint charts. The native homology successor term comparison
is then natural in the original spectral-object map.

Every current and next omitted-interval bound is retained for both
spectral objects. No successor compatibility is supplied as an extra law.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : SpectralObject C EInt}

/-- The native cycle coefficient map commutes with the earned mixed-window endpoint chart. -/
@[reassoc]
theorem Hom.pageCyclesEndpointIso_naturality (φ : X ⟶ Y) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (brX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bnX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1))
    (brY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) r)
    (bnY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) (r + 1)) :
    HomologicalComplex.cyclesMap (φ.spectralSequencePageMap skeletalPageCore r hr) pq ≫
        (Y.pageCyclesEndpointIso r hr pq brY bnY).hom =
      (X.pageCyclesEndpointIso r hr pq brX bnX).hom ≫
        φ.stableIntervalMap (pq.1 + pq.2)
          (show ((-pq.1 - 1 : ℤ) : EInt) ≤ ((-pq.1 : ℤ) : EInt) by simp) := by
  rw [← Y.page_iCycles_endpoint r hr pq brY bnY, ← Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc,
    φ.pageEndpointIsoAt_naturality r hr pq (pq.1 + pq.2) (-pq.1) rfl rfl
      brX.lower brX.upper brY.lower brY.upper,
    ← Category.assoc, X.page_iCycles_endpoint]

/-- The native homology coefficient map commutes with the earned endpoint chart. -/
@[reassoc]
theorem Hom.pageHomologyEndpointIso_naturality (φ : X ⟶ Y) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (brX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bnX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1))
    (brY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) r)
    (bnY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) (r + 1)) :
    HomologicalComplex.homologyMap (φ.spectralSequencePageMap skeletalPageCore r hr) pq ≫
        (Y.pageHomologyEndpointIso r hr pq bnY).hom =
      (X.pageHomologyEndpointIso r hr pq bnX).hom ≫
        φ.stableIntervalMap (pq.1 + pq.2)
          (show ((-pq.1 - 1 : ℤ) : EInt) ≤ ((-pq.1 : ℤ) : EInt) by simp) := by
  apply (cancel_epi (((X.skeletalSpectralSequence).page r).homologyπ pq)).1
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality,
    Category.assoc, Y.page_homologyπ_endpoint,
    φ.pageCyclesEndpointIso_naturality r hr pq brX bnX brY bnY,
    ← Category.assoc, X.page_homologyπ_endpoint]

/-- The actual native homology-successor term comparison commutes with the original coefficient map. -/
@[reassoc]
theorem Hom.nativeSuccessorIso_naturality (φ : X ⟶ Y) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ)
    (brX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) r)
    (bnX : PageEndpointBounds X (pq.1 + pq.2) (-pq.1) (r + 1))
    (brY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) r)
    (bnY : PageEndpointBounds Y (pq.1 + pq.2) (-pq.1) (r + 1)) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f pq ≫
        (Y.nativeSuccessorIso r hr pq brY bnY).hom =
      (X.nativeSuccessorIso r hr pq brX bnX).hom ≫
        (φ.spectralSequencePageMap skeletalPageCore (r + 1) (by omega)).f pq := by
  rw [X.nativeSuccessorIso_eq_stabilizedPageIso, Y.nativeSuccessorIso_eq_stabilizedPageIso]
  exact φ.stabilizedPageIso_naturality r (r + 1) hr (by omega) pq
    (pq.1 + pq.2) (-pq.1) rfl rfl brX bnX brY bnY

end CategoryTheory.Abelian.SpectralObject
