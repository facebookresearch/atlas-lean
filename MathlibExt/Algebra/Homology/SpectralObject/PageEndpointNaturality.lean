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

public import MathlibExt.Algebra.Homology.SpectralObject.PageEndpointComparison
public import MathlibExt.Algebra.Homology.SpectralSequencePairingNaturality

/-!
# Naturality of native endpoint-padding page charts

A spectral-object morphism acts on a finite page through its native
window map. The page-window chart and the endpoint-padding chart are
both natural in this original morphism. Their composite therefore
commutes with the native endpoint interval map whenever both omitted
lower and upper intervals satisfy the stated vanishing hypotheses.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : SpectralObject C EInt}

/-- The earned finite-page endpoint comparison commutes with the actual spectral-object map. -/
@[reassoc]
theorem Hom.pageEndpointIsoAt_naturality (φ : X ⟶ Y)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (hleftX : IsZero ((X.H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hrightX : IsZero ((X.H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤)))))
    (hleftY : IsZero ((Y.H (n + 1)).obj (mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt))))))
    (hrightY : IsZero ((Y.H (n - 1)).obj (mk₁
      (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f pq ≫
        (Y.pageEndpointIsoAt r hr pq n a hn ha hleftY hrightY).hom =
      (X.pageEndpointIsoAt r hr pq n a hn ha hleftX hrightX).hom ≫
        φ.stableIntervalMap n (show ((a - 1 : ℤ) : EInt) ≤ (a : EInt) by simp) := by
  subst n a
  dsimp only [pageEndpointIsoAt, Iso.trans_hom, pageWindowIsoAt]
  rw [← Category.assoc, Hom.pageMap_pageWindowIso, Category.assoc]
  dsimp only [Hom.windowHom]
  rw [φ.finiteIntervalPaddingIso_naturality (pq.1 + pq.2)
    (show ((-pq.1 - r : ℤ) : EInt) ≤ ((-pq.1 - 1 : ℤ) : EInt) by simp; omega)
    (show ((-pq.1 - 1 : ℤ) : EInt) ≤ ((-pq.1 : ℤ) : EInt) by simp)
    (show ((-pq.1 : ℤ) : EInt) ≤ ((-pq.1 + r - 1 : ℤ) : EInt) by simp; omega)
    hleftX hrightX hleftY hrightY]
  simp only [Category.assoc]

end CategoryTheory.Abelian.SpectralObject
