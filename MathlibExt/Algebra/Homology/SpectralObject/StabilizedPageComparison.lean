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

public import MathlibExt.Algebra.Homology.SpectralObject.PageEndpointNaturality

/-!
# Comparisons of stabilized native page terms

Two page terms with the same total degree and filtration cut are
compared through their actual endpoint-padding charts. The assumptions
are the two omitted-interval cohomology vanishings at each page width.
The resulting comparison retains the original bottom-to-cut
representatives, has literal inverse and composition equations, and is
natural in spectral-object morphisms.

These are comparisons of native page terms through the fixed endpoint
interval. Their construction uses the existing page and endpoint maps.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The two original omitted-interval vanishings that earn an endpoint chart for a page term. -/
structure PageEndpointBounds (X : SpectralObject C EInt) (n a r : ℤ) : Prop where
  lower : IsZero ((X.H (n + 1)).obj
    (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ((a - r : ℤ) : EInt)))))
  upper : IsZero ((X.H (n - 1)).obj
    (mk₁ (homOfLE (le_top : ((a + r - 1 : ℤ) : EInt) ≤ ⊤))))

/-- The comparison of two stabilized native terms through the same actual endpoint interval. -/
def stabilizedPageIso (X : SpectralObject C EInt) (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (pq : ℤ × ℤ) (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (br : PageEndpointBounds X n a r) (bs : PageEndpointBounds X n a s) :
    ((X.skeletalSpectralSequence).page r).X pq ≅ ((X.skeletalSpectralSequence).page s).X pq :=
  X.pageEndpointIsoAt r hr pq n a hn ha br.lower br.upper ≪≫
    (X.pageEndpointIsoAt s hs pq n a hn ha bs.lower bs.upper).symm

/-- The comparison at an unchanged page width is the identity. -/
@[simp]
theorem stabilizedPageIso_self (X : SpectralObject C EInt) (r : ℤ) (hr : 1 ≤ r)
    (pq : ℤ × ℤ) (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (br : PageEndpointBounds X n a r) :
    X.stabilizedPageIso r r hr hr pq n a hn ha br br = Iso.refl _ := by
  apply Iso.ext
  simp only [stabilizedPageIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id, Iso.refl_hom]

/-- Reversing the two native page widths gives the actual inverse comparison. -/
theorem stabilizedPageIso_symm (X : SpectralObject C EInt) (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (pq : ℤ × ℤ) (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (br : PageEndpointBounds X n a r) (bs : PageEndpointBounds X n a s) :
    (X.stabilizedPageIso r s hr hs pq n a hn ha br bs).symm =
      X.stabilizedPageIso s r hs hr pq n a hn ha bs br := by
  apply Iso.ext
  rfl

/-- Three stabilized widths give the literal composite through the same endpoint interval. -/
theorem stabilizedPageIso_trans (X : SpectralObject C EInt) (r s t : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (pq : ℤ × ℤ) (n a : ℤ) (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (br : PageEndpointBounds X n a r) (bs : PageEndpointBounds X n a s)
    (bt : PageEndpointBounds X n a t) :
    X.stabilizedPageIso r s hr hs pq n a hn ha br bs ≪≫
        X.stabilizedPageIso s t hs ht pq n a hn ha bs bt =
      X.stabilizedPageIso r t hr ht pq n a hn ha br bt := by
  apply Iso.ext
  simp only [stabilizedPageIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The comparison retains the literal original bottom-to-cut representative. -/
@[reassoc]
theorem endpointStepToPageAt_stabilized (X : SpectralObject C EInt) (r s : ℤ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (br : PageEndpointBounds X n a r) (bs : PageEndpointBounds X n a s) :
    X.endpointStepToPageAt r hr pq n a hn ha ≫
        (X.stabilizedPageIso r s hr hs pq n a hn ha br bs).hom =
      X.endpointStepToPageAt s hs pq n a hn ha := by
  apply (cancel_mono (X.pageEndpointIsoAt s hs pq n a hn ha bs.lower bs.upper).hom).1
  dsimp only [stabilizedPageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [X.endpointStepToPageAt_comparison, X.endpointStepToPageAt_comparison]

/-- Actual spectral-object coefficient maps commute with the stabilized-term comparison. -/
@[reassoc]
theorem Hom.stabilizedPageIso_naturality {X Y : SpectralObject C EInt} (φ : X ⟶ Y)
    (r s : ℤ) (hr : 1 ≤ r) (hs : 1 ≤ s) (pq : ℤ × ℤ) (n a : ℤ)
    (hn : n = pq.1 + pq.2) (ha : a = -pq.1)
    (brX : PageEndpointBounds X n a r) (bsX : PageEndpointBounds X n a s)
    (brY : PageEndpointBounds Y n a r) (bsY : PageEndpointBounds Y n a s) :
    (φ.spectralSequencePageMap skeletalPageCore r hr).f pq ≫
        (Y.stabilizedPageIso r s hr hs pq n a hn ha brY bsY).hom =
      (X.stabilizedPageIso r s hr hs pq n a hn ha brX bsX).hom ≫
        (φ.spectralSequencePageMap skeletalPageCore s hs).f pq := by
  apply (cancel_mono (Y.pageEndpointIsoAt s hs pq n a hn ha bsY.lower bsY.upper).hom).1
  dsimp only [stabilizedPageIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id,
    φ.pageEndpointIsoAt_naturality r hr pq n a hn ha brX.lower brX.upper brY.lower brY.upper,
    φ.pageEndpointIsoAt_naturality s hs pq n a hn ha bsX.lower bsX.upper bsY.lower bsY.upper,
    Iso.inv_hom_id_assoc]

end CategoryTheory.Abelian.SpectralObject
