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

public import MathlibExt.Algebra.Homology.SpectralObject.EndpointWindowRepresentatives
public import MathlibExt.Algebra.Homology.FilteredDGPairing.PageEdges

/-!
# Native page terms and endpoint intervals

At total degree `n=p+q` and cut `a=-p`, page `r` has the native
window with cuts `a-r,a-1,a,a+r-1`. Vanishing of the omitted lower
interval in degree `n+1` and upper interval in degree `n-1` gives a
canonical comparison with the endpoint interval `Eⁿ(⊥,a-1,a,⊤)`.

The comparison sends the original bottom-to-cut representative to the
native endpoint representative. This follows from the existing page
chart and the proved endpoint-padding representative equation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C] (X : SpectralObject C EInt)

/-- The bottom-to-cut cohomology class mapped through the actual long-interval page edge. -/
def endpointStepToPageAt (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1) :
    X.stableIntervalStep n (a : EInt) ⟶ ((X.skeletalSpectralSequence).page r).X pq :=
  (X.H n).map (homMk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt)))
    (𝟙 (a : EInt)) (by subsingleton)) ≫
    PairingEdges.intervalToPageAt X r hr pq n a hn ha

/-- The native page chart followed by the earned endpoint-padding isomorphism. -/
def pageEndpointIsoAt (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    ((X.skeletalSpectralSequence).page r).X pq ≅
      X.stableIntervalObj n (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) :=
  X.pageWindowIsoAt r hr pq n a hn ha ≪≫
    X.finiteIntervalPaddingIso n
      (show ((a - r : ℤ) : EInt) ≤ ((a - 1 : ℤ) : EInt) by simp; omega)
      (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp)
      (show (a : EInt) ≤ ((a + r - 1 : ℤ) : EInt) by simp; omega) hleft hright

/-- The actual bottom-to-cut page representative is retained under the endpoint comparison. -/
@[reassoc]
theorem endpointStepToPageAt_comparison (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    X.endpointStepToPageAt r hr pq n a hn ha ≫
        (X.pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom =
      X.stableIntervalStepToStable n
        (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
  dsimp only [endpointStepToPageAt, pageEndpointIsoAt, Iso.trans_hom]
  rw [Category.assoc, PairingEdges.intervalToPageAt_window_assoc, ← Category.assoc]
  exact X.endpointStepToWindow_padding n
    (show ((a - r : ℤ) : EInt) ≤ ((a - 1 : ℤ) : EInt) by simp; omega)
    (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp)
    (show (a : EInt) ≤ ((a + r - 1 : ℤ) : EInt) by simp; omega) hleft hright

/-- The bottom-to-cut representative is epic at every page satisfying the omitted-interval bounds. -/
theorem endpointStepToPageAt_epi (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleft : IsZero ((X.H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hright : IsZero ((X.H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    Epi (X.endpointStepToPageAt r hr pq n a hn ha) := by
  have : Epi (X.endpointStepToPageAt r hr pq n a hn ha ≫
      (X.pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom) := by
    rw [X.endpointStepToPageAt_comparison]
    infer_instance
  exact epi_of_epi _ (X.pageEndpointIsoAt r hr pq n a hn ha hleft hright).hom

end CategoryTheory.Abelian.SpectralObject
