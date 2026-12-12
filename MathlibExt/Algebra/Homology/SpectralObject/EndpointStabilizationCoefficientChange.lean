/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.AbutmentFiltration
public import MathlibExt.Algebra.Homology.SpectralObject.Functor

/-!
# Exact coefficient change of finite endpoint comparisons

An additive functor preserving finite limits and finite colimits transports
the two endpoint vanishings to the same endpoints and degrees.
The finite-window padding comparison commutes with the canonical
interval comparisons under this functor. Composing with the kernel-filtration
chart retains the same finite-window graded comparison.

The endpoint hypotheses remain in degrees `n+1` and `n-1`. The same endpoints
and cohomological degree are used on both sides.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe uC vC uD vD uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {ι : Type uI} [Preorder ι] [OrderBot ι] [OrderTop ι]
  (Y : CategoryTheory.Abelian.SpectralObject C ι) (n : ℤ)
  {i₀ i₁ i₂ i₃ : ι} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃)
  (hleft : IsZero ((Y.H (n + 1)).obj (mk₁ (homOfLE (bot_le : (⊥ : ι) ≤ i₀)))))
  (hright : IsZero ((Y.H (n - 1)).obj (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : ι))))))

/-- Let F : C → D be additive and preserve finite limits and colimits between abelian categories, and
let Y be indexed by a bounded preorder. For i₀ ≤ i₁ ≤ i₂ ≤ i₃ and integer n, assume zero H^(n+1)(⊥ →
i₀) and H^(n−1)(i₃ → ⊤). Exact coefficient change preserves the padding square, using the same
endpoint vanishings transported by the functor. -/
@[reassoc]
theorem mapSpectralObject_finiteIntervalPaddingIso_hom :
    F.map (Y.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom ≫
        (F.mapSpectralObjectEIso Y (stableIntervalLeft i₁)
          (stableIntervalMiddle h₁₂) (stableIntervalRight i₂)
          (n - 1) n (n + 1) (by omega) (by omega)).hom =
      (F.mapSpectralObjectEIso Y (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
        ((F.mapSpectralObject Y).finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃
          (F.map_isZero hleft) (F.map_isZero hright)).hom := by
  let YF := F.mapSpectralObject Y
  let L := Y.isoMapFourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃
    bot_le h₀₁ h₁₂ h₂₃ (n - 1) n (n + 1) hleft (by omega) (by omega)
  let LF := YF.isoMapFourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃
    bot_le h₀₁ h₁₂ h₂₃ (n - 1) n (n + 1) (F.map_isZero hleft) (by omega) (by omega)
  let R := Y.isoMapFourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι)
    bot_le h₁₂ h₂₃ le_top (n - 1) n (n + 1) hright (by omega) (by omega)
  let RF := YF.isoMapFourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι)
    bot_le h₁₂ h₂₃ le_top (n - 1) n (n + 1) (F.map_isZero hright) (by omega) (by omega)
  let eWindow := F.mapSpectralObjectEIso Y (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
    (n - 1) n (n + 1) (by omega) (by omega)
  let eMiddle := F.mapSpectralObjectEIso Y (homOfLE (bot_le : (⊥ : ι) ≤ i₁))
    (homOfLE h₁₂) (homOfLE h₂₃) (n - 1) n (n + 1) (by omega) (by omega)
  let eStable := F.mapSpectralObjectEIso Y (stableIntervalLeft i₁)
    (stableIntervalMiddle h₁₂) (stableIntervalRight i₂)
    (n - 1) n (n + 1) (by omega) (by omega)
  have hL : F.map L.hom ≫ eWindow.hom = eMiddle.hom ≫ LF.hom := by
    exact F.mapSpectralObjectEIso_map Y
      (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE h₂₃)
      (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
      (fourδ₁Toδ₀' (⊥ : ι) i₀ i₁ i₂ i₃ bot_le h₀₁ h₁₂ h₂₃)
      (n - 1) n (n + 1) (by omega) (by omega)
  have hR : F.map R.hom ≫ eStable.hom = eMiddle.hom ≫ RF.hom := by
    exact F.mapSpectralObjectEIso_map Y
      (homOfLE (bot_le : (⊥ : ι) ≤ i₁)) (homOfLE h₁₂) (homOfLE h₂₃)
      (stableIntervalLeft i₁) (stableIntervalMiddle h₁₂) (stableIntervalRight i₂)
      (fourδ₄Toδ₃' (⊥ : ι) i₁ i₂ i₃ (⊤ : ι) bot_le h₁₂ h₂₃ le_top)
      (n - 1) n (n + 1) (by omega) (by omega)
  have hId : F.map L.hom ≫ F.map L.inv = 𝟙 _ := by
    rw [← F.map_comp, L.hom_inv_id, F.map_id]
  have hLinv : F.map L.inv ≫ eMiddle.hom = eWindow.hom ≫ LF.inv := by
    apply (cancel_epi (F.map L.hom)).1
    rw [← Category.assoc, hId, Category.id_comp, ← Category.assoc, hL,
      Category.assoc, LF.hom_inv_id, Category.comp_id]
  change F.map (L.inv ≫ R.hom) ≫ eStable.hom = eWindow.hom ≫ (LF.inv ≫ RF.hom)
  rw [F.map_comp, Category.assoc, hR, ← Category.assoc, hLinv, Category.assoc]

/-- Let F : C → D be additive and preserve finite limits and colimits between abelian categories, and
let Y be indexed by a bounded preorder. For i₀ ≤ i₁ ≤ i₂ ≤ i₃ and integer n, assume zero H^(n+1)(⊥ →
i₀) and H^(n−1)(i₃ → ⊤). The inverse endpoint comparison obeys the same exact-functor square. -/
@[reassoc]
theorem mapSpectralObject_finiteIntervalPaddingIso_inv :
    F.map (Y.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).inv ≫
        (F.mapSpectralObjectEIso Y (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
          (n - 1) n (n + 1) (by omega) (by omega)).hom =
      (F.mapSpectralObjectEIso Y (stableIntervalLeft i₁)
        (stableIntervalMiddle h₁₂) (stableIntervalRight i₂)
        (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
        ((F.mapSpectralObject Y).finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃
          (F.map_isZero hleft) (F.map_isZero hright)).inv := by
  let P := Y.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright
  let PF := (F.mapSpectralObject Y).finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃
    (F.map_isZero hleft) (F.map_isZero hright)
  have hId : F.map P.hom ≫ F.map P.inv = 𝟙 _ := by
    rw [← F.map_comp, P.hom_inv_id, F.map_id]
  apply (cancel_epi (F.map P.hom)).1
  rw [← Category.assoc, hId, Category.id_comp, ← Category.assoc,
    mapSpectralObject_finiteIntervalPaddingIso_hom, Category.assoc,
    PF.hom_inv_id, Category.comp_id]

/-- Let F : C → D be additive and preserve finite limits and colimits between abelian categories, and
let Y be indexed by a bounded preorder. For i₀ ≤ i₁ ≤ i₂ ≤ i₃ and integer n, assume zero H^(n+1)(⊥ →
i₀) and H^(n−1)(i₃ → ⊤). Transporting endpoint padding and then using the mapped spectral object's
restriction-kernel grade gives its finite-window kernel-grade chart. -/
@[reassoc]
theorem mapSpectralObject_finiteIntervalKernelGradedIso :
    F.map (Y.finiteIntervalPaddingIso n h₀₁ h₁₂ h₂₃ hleft hright).hom ≫
        (F.mapSpectralObjectEIso Y (stableIntervalLeft i₁)
          (stableIntervalMiddle h₁₂) (stableIntervalRight i₂)
          (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
        ((F.mapSpectralObject Y).stableIntervalKernelGradedIso n h₁₂).hom =
      (F.mapSpectralObjectEIso Y (homOfLE h₀₁) (homOfLE h₁₂) (homOfLE h₂₃)
        (n - 1) n (n + 1) (by omega) (by omega)).hom ≫
        ((F.mapSpectralObject Y).finiteIntervalKernelGradedIso n h₀₁ h₁₂ h₂₃
          (F.map_isZero hleft) (F.map_isZero hright)).hom := by
  dsimp only [finiteIntervalKernelGradedIso, finiteIntervalImageCokernelIso,
    stableIntervalKernelGradedIso, Iso.trans_hom]
  rw [← Category.assoc, mapSpectralObject_finiteIntervalPaddingIso_hom,
    Category.assoc]

end CategoryTheory.Functor
