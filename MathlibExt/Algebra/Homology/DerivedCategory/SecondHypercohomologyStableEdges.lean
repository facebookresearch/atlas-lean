/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.SecondHypercohomologyCanonicalEdges

meta import Lean.Elab.Tactic.Omega

/-!
# Stable-page inclusions of the second hypercohomology sequence

On the zero column, every incoming boundary object is below its lower
Postnikov cut. Its native cycle quotient is therefore invertible. This gives
an actual inclusion of each finite page into page two. The native endpoint
padding maps preserve that inclusion, and the canonical vertical edge factors
through the computed finite stable page and the actual filtration quotient.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

private theorem postnikovColumnIncoming_isZero (K : DerivedCategory.Plus C) (q : ℤ)
    {i₃ : EInt} (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃) :
    IsZero (((secondHypercohomologySpectralObject F K).H (q - 1)).obj
      (mk₁ (homOfLE h₂₃))) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let L := (t.truncGE (q + 1)).obj ((t.eTruncLT.obj i₃).obj K)
  haveI : L.IsGE (q + 1) := by dsimp [L, t]; infer_instance
  haveI := F.rightDerivedFunctorPlus_obj_isGE L (q + 1)
  change IsZero ((DerivedCategory.Plus.homologyFunctor D (q - 1)).obj
    (F.rightDerivedFunctorPlus.obj L))
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ (q + 1) (q - 1) (by omega)

private theorem postnikovColumnPi_isIso (K : DerivedCategory.Plus C) (q : ℤ)
    {i₀ i₃ : EInt} (h₀₁ : i₀ ≤ (q : EInt)) (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃) :
    IsIso ((secondHypercohomologySpectralObject F K).πE
      (homOfLE h₀₁) (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
      (homOfLE h₂₃) (q - 1) q (q + 1) (by omega) rfl) := by
  let Y := secondHypercohomologySpectralObject F K
  have hz := postnikovColumnIncoming_isZero F K q h₂₃
  haveI : Mono (Y.πE (homOfLE h₀₁)
      (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
      (homOfLE h₂₃) (q - 1) q (q + 1) (by omega) rfl) :=
    (Y.cokernelSequenceCyclesE_exact _ _ _ (q - 1) q (q + 1) (by omega) rfl).mono_g
      (hz.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- The actual zero-column interval includes into its original middle interval
through native cycles. The inverse quotient is earned from lower-cut vanishing. -/
def secondHypercohomologyColumnIntervalInclusion (K : DerivedCategory.Plus C) (q : ℤ)
    {i₀ i₃ : EInt} (h₀₁ : i₀ ≤ (q : EInt)) (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃) :
    (secondHypercohomologySpectralObject F K).E (homOfLE h₀₁)
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (homOfLE h₂₃) (q - 1) q (q + 1) (by omega) rfl ⟶
      ((secondHypercohomologySpectralObject F K).H q).obj
        (mk₁ (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))) := by
  let Y := secondHypercohomologySpectralObject F K
  let g := homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
  haveI := postnikovColumnPi_isIso F K q h₀₁ h₂₃
  exact inv (Y.πE (homOfLE h₀₁) g (homOfLE h₂₃)
    (q - 1) q (q + 1) (by omega) rfl) ≫ Y.iCycles (homOfLE h₀₁) g q

/-- The original middle-interval map is a monomorphism. -/
instance secondHypercohomologyColumnIntervalInclusion_mono
    (K : DerivedCategory.Plus C) (q : ℤ) {i₀ i₃ : EInt}
    (h₀₁ : i₀ ≤ (q : EInt)) (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃) :
    Mono (secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃) := by
  haveI := postnikovColumnPi_isIso F K q h₀₁ h₂₃
  dsimp only [secondHypercohomologyColumnIntervalInclusion]
  infer_instance

/-- This interval inclusion preserves the original cycle representative. -/
@[reassoc]
theorem secondHypercohomologyColumnIntervalInclusion_π
    (K : DerivedCategory.Plus C) (q : ℤ) {i₀ i₃ : EInt}
    (h₀₁ : i₀ ≤ (q : EInt)) (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃) :
    (secondHypercohomologySpectralObject F K).πE (homOfLE h₀₁)
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (homOfLE h₂₃) (q - 1) q (q + 1) (by omega) rfl ≫
      secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ =
        (secondHypercohomologySpectralObject F K).iCycles (homOfLE h₀₁)
          (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) q := by
  haveI := postnikovColumnPi_isIso F K q h₀₁ h₂₃
  simp only [secondHypercohomologyColumnIntervalInclusion, IsIso.hom_inv_id_assoc]

/-- Every actual endpoint-index map retaining the middle interval preserves
the inclusion. No compatibility of readers is supplied as a hypothesis. -/
@[reassoc]
theorem secondHypercohomologyColumnIntervalInclusion_map
    (K : DerivedCategory.Plus C) (q : ℤ) {i₀ i₃ i₀' i₃' : EInt}
    (h₀₁ : i₀ ≤ (q : EInt)) (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃)
    (h₀₁' : i₀' ≤ (q : EInt)) (h₂₃' : ((q + 1 : ℤ) : EInt) ≤ i₃')
    (α : mk₃ (homOfLE h₀₁)
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) (homOfLE h₂₃) ⟶
      mk₃ (homOfLE h₀₁')
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) (homOfLE h₂₃')) :
    (secondHypercohomologySpectralObject F K).map (homOfLE h₀₁)
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) (homOfLE h₂₃)
        (homOfLE h₀₁')
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)) (homOfLE h₂₃')
        α (q - 1) q (q + 1) (by omega) rfl ≫
      secondHypercohomologyColumnIntervalInclusion F K q h₀₁' h₂₃' =
        secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ := by
  let Y := secondHypercohomologySpectralObject F K
  let g := homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp)
  let β := homMk₂ (α.app 0) (α.app 1) (α.app 2) (by subsingleton) (by subsingleton)
  apply (cancel_epi (Y.πE (homOfLE h₀₁) g (homOfLE h₂₃)
    (q - 1) q (q + 1) (by omega) rfl)).mp
  rw [← Category.assoc,
    Y.πE_map (homOfLE h₀₁) g (homOfLE h₂₃) (homOfLE h₀₁') g (homOfLE h₂₃')
      α β (q - 1) q (q + 1) (by subsingleton) (by omega) rfl,
    Category.assoc, secondHypercohomologyColumnIntervalInclusion_π,
    secondHypercohomologyColumnIntervalInclusion_π]
  simpa only [Functor.map_id, Category.comp_id] using
    Y.cyclesMap_i (homOfLE h₀₁) g (homOfLE h₀₁') g β (𝟙 (mk₁ g)) q (by subsingleton)

private theorem finiteIntervalPadding_columnInclusion_comp
    (K : DerivedCategory.Plus C) (q : ℤ) {i₀ i₃ : EInt}
    (h₀₁ : i₀ ≤ (q : EInt)) (h₂₃ : ((q + 1 : ℤ) : EInt) ≤ i₃)
    (hleft : IsZero (((secondHypercohomologySpectralObject F K).H (q + 1)).obj
      (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ i₀)))))
    (hright : IsZero (((secondHypercohomologySpectralObject F K).H (q - 1)).obj
      (mk₁ (homOfLE (le_top : i₃ ≤ (⊤ : EInt)))))) :
    ((secondHypercohomologySpectralObject F K).finiteIntervalPaddingIso q h₀₁
        (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp) h₂₃ hleft hright).hom ≫
      secondHypercohomologyColumnIntervalInclusion F K q bot_le le_top =
        secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ := by
  let Y := secondHypercohomologySpectralObject F K
  let h₁₂ : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  let L := Y.isoMapFourδ₁Toδ₀' (⊥ : EInt) i₀ (q : EInt)
    ((q + 1 : ℤ) : EInt) i₃ bot_le h₀₁ h₁₂ h₂₃
    (q - 1) q (q + 1) hleft (by omega) rfl
  let R := Y.isoMapFourδ₄Toδ₃' (⊥ : EInt) (q : EInt)
    ((q + 1 : ℤ) : EInt) i₃ (⊤ : EInt) bot_le h₁₂ h₂₃ le_top
    (q - 1) q (q + 1) hright (by omega) rfl
  have hL : L.hom ≫ secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ =
      secondHypercohomologyColumnIntervalInclusion F K q bot_le h₂₃ := by
    exact secondHypercohomologyColumnIntervalInclusion_map F K q bot_le h₂₃ h₀₁ h₂₃
      (fourδ₁Toδ₀' (⊥ : EInt) i₀ (q : EInt) ((q + 1 : ℤ) : EInt) i₃
        bot_le h₀₁ h₁₂ h₂₃)
  have hR : R.hom ≫ secondHypercohomologyColumnIntervalInclusion F K q bot_le le_top =
      secondHypercohomologyColumnIntervalInclusion F K q bot_le h₂₃ := by
    exact secondHypercohomologyColumnIntervalInclusion_map F K q bot_le h₂₃ bot_le le_top
      (fourδ₄Toδ₃' (⊥ : EInt) (q : EInt) ((q + 1 : ℤ) : EInt) i₃ (⊤ : EInt)
        bot_le h₁₂ h₂₃ le_top)
  change (L.inv ≫ R.hom) ≫ _ = _
  rw [Category.assoc, hR, ← hL, ← Category.assoc, L.inv_hom_id, Category.id_comp]

/-- The actual finite zero-column page includes into page two by native
cycles. This does not use a stable-page isomorphism to define the inclusion. -/
def secondHypercohomologyPageToPageTwoColumn (K : DerivedCategory.Plus C)
    (q r : ℤ) (hr : 2 ≤ r) :
    ((secondHypercohomologySpectralSequence F K).page r hr).X (0, q) ⟶
      ((secondHypercohomologySpectralSequence F K).page 2).X (0, q) := by
  let Y := secondHypercohomologySpectralObject F K
  let h₀₁ : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; omega
  let h₂₃ : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by simp; omega
  exact (Y.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr
      (0, q) ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
      ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
      (q - 1) q (q + 1) (by dsimp; omega) (by omega) rfl).hom ≫
    secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ ≫
    (Y.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
      (0, q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)).inv

/-- Each actual zero-column page embeds into page two. -/
instance secondHypercohomologyPageToPageTwoColumn_mono
    (K : DerivedCategory.Plus C) (q r : ℤ) (hr : 2 ≤ r) :
    Mono (secondHypercohomologyPageToPageTwoColumn F K q r hr) := by
  dsimp only [secondHypercohomologyPageToPageTwoColumn]
  infer_instance

/-- The vertical edge factors through the computed finite stable page and
its native inclusion. Both omitted-interval vanishings follow from the displayed bound. -/
theorem secondHypercohomologyCanonicalVerticalEdge_stablePage
    (K : DerivedCategory.Plus C) (a : ℤ) [K.IsGE a] (q r : ℤ)
    (hr : secondHypercohomologyStabilizationIndex 0 q a ≤ r) :
    let Y := secondHypercohomologySpectralObject F K
    let hr₂ : 2 ≤ r := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
    let h₀₁ : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; omega
    let h₁₂ : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
    let h₂₃ : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by simp; omega
    let hLeft := secondHypercohomologyLeftEndpoint_isZero F K a (q - r + 2)
      (q + 1) (by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)
    let hRight := secondHypercohomologyRightEndpoint_isZero F K (q + r - 1)
      (q - 1) (by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)
    let e := Y.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr₂
      (0, q) ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
      ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
      (q - 1) q (q + 1) (by dsimp; omega) (by omega) rfl ≪≫
        Y.finiteIntervalKernelGradedIso q h₀₁ h₁₂ h₂₃ hLeft hRight
    secondHypercohomologyCanonicalVerticalEdge F K q =
      secondHypercohomologyCanonicalFiltrationProjection F K q ≫ e.inv ≫
        secondHypercohomologyPageToPageTwoColumn F K q r hr₂ := by
  let Y := secondHypercohomologySpectralObject F K
  have hr₂ : 2 ≤ r := by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega
  let h₀₁ : ((q - r + 2 : ℤ) : EInt) ≤ (q : EInt) := by simp; omega
  let h₁₂ : (q : EInt) ≤ ((q + 1 : ℤ) : EInt) := by simp
  let h₂₃ : ((q + 1 : ℤ) : EInt) ≤ ((q + r - 1 : ℤ) : EInt) := by simp; omega
  let hLeft := secondHypercohomologyLeftEndpoint_isZero F K a (q - r + 2)
    (q + 1) (by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)
  let hRight := secondHypercohomologyRightEndpoint_isZero F K (q + r - 1)
    (q - 1) (by dsimp [secondHypercohomologyStabilizationIndex] at hr; omega)
  let g := Y.spectralSequencePageXIso Abelian.SpectralObject.coreE₂Cohomological r hr₂
    (0, q) ((q - r + 2 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    ((q + r - 1 : ℤ) : EInt) rfl rfl rfl rfl
    (q - 1) q (q + 1) (by dsimp; omega) (by omega) rfl
  let s := Y.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
    (0, q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl q (by dsimp; omega)
  let pad := Y.finiteIntervalPaddingIso q h₀₁ h₁₂ h₂₃ hLeft hRight
  have hPad : pad.hom ≫ secondHypercohomologyStableToPageTwo F K q =
      secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ ≫ s.inv := by
    change pad.hom ≫ (secondHypercohomologyColumnIntervalInclusion F K q
      bot_le le_top ≫ s.inv) = _
    rw [← Category.assoc, finiteIntervalPadding_columnInclusion_comp]
  have hPage : secondHypercohomologyPageToPageTwoColumn F K q r hr₂ =
      g.hom ≫ secondHypercohomologyColumnIntervalInclusion F K q h₀₁ h₂₃ ≫ s.inv := rfl
  change secondHypercohomologyCanonicalVerticalEdge F K q =
    secondHypercohomologyCanonicalFiltrationProjection F K q ≫
      (g ≪≫ Y.finiteIntervalKernelGradedIso q h₀₁ h₁₂ h₂₃ hLeft hRight).inv ≫
      secondHypercohomologyPageToPageTwoColumn F K q r hr₂
  rw [hPage]
  simp only [Abelian.SpectralObject.finiteIntervalKernelGradedIso,
    Abelian.SpectralObject.finiteIntervalImageCokernelIso,
    Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← hPad]
  simp only [secondHypercohomologyCanonicalVerticalEdge,
    Abelian.SpectralObject.stableIntervalKernelGradedIso,
    Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]

end CategoryTheory.Functor
