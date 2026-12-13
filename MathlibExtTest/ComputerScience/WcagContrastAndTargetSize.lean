/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.ComputerScience.WcagContrastAndTargetSize
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for contrast and pointer-target requirements in WCAG 2.2

Black, white, and a mixed-channel colour have luminances in `[0, 1]`. The
unrounded ratio test accepts `21` and rejects `21.01` for black and white in both
argument orders; for a mid-grey pair it accepts `3.4` and rejects `3.401`. The
threshold agreement is exercised below the threshold
(channel 10) and above it (channel 11). Large-scale text is exercised through each of
its three disjuncts and its negation; the AA and AAA text criteria through their
large and non-large corollaries and incidental, logotype, and non-text exemptions at
failing ratios; non-text contrast through concrete interface and graphic corollaries,
including needed information exempted at a failing adjacent-colour ratio and matching
non-exempt failures; pointer targets through size, exception, and failure cases, including a
spacing-only target that passes AA but fails AAA; and the reference-pixel estimate
through corollary intervals for one and 24 nominal reference pixels.

Source: W3C, *Web Content Accessibility Guidelines (WCAG) 2.2*, Recommendation,
12 December 2024, https://www.w3.org/TR/2024/REC-WCAG22-20241212/,
glossary entries relative luminance, contrast ratio, large scale (text), and CSS pixel;
SC 1.4.3, 1.4.6, 1.4.11, 2.5.5, and 2.5.8. The sRGB linearization is from
IEC 61966-2-1:1999, *Default RGB colour space — sRGB*.
-/

namespace MathlibExtTest.ComputerScience.WcagContrastAndTargetSize

open WCAG22

private theorem threshold_of (channel : Fin 256) :
    (channel.val : ℝ) / 255 ≤ 0.03928 ↔ (channel.val : ℝ) / 255 ≤ 0.04045 :=
  luminance_contrast_and_target_size_specification.1 channel

private theorem luminance_of (red green blue : Fin 256) :
    relativeLuminance red green blue ∈ Set.Icc (0 : ℝ) 1 :=
  luminance_contrast_and_target_size_specification.2.1 red green blue

private theorem contrast_of (u v : ℝ) : u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
    contrastRatio u v ∈ Set.Icc (1 : ℝ) 21 :=
  luminance_contrast_and_target_size_specification.2.2.1 u v

private theorem meets_of (u v required : ℝ) :
    MeetsRatio u v required ↔ required ≤ (max u v + 0.05) / (min u v + 0.05) :=
  luminance_contrast_and_target_size_specification.2.2.2.1 u v required

private theorem large_of (text : TextContext) :
    LargeScale text ↔
      18 ≤ text.pointSize ∨ (text.bold ∧ 14 ≤ text.pointSize) ∨ text.equivalentLargeCJK :=
  luminance_contrast_and_target_size_specification.2.2.2.2.1 text

private theorem textAA_of (text : TextContext) (u v : ℝ) :
    TextAA text u v ↔
      ((text.textOrImageOfText ∧ ¬text.incidental ∧ ¬text.logotype) →
        (LargeScale text → 3 ≤ contrastRatio u v) ∧
        (¬LargeScale text → 4.5 ≤ contrastRatio u v)) :=
  luminance_contrast_and_target_size_specification.2.2.2.2.2.1 text u v

private theorem textAAA_of (text : TextContext) (u v : ℝ) :
    TextAAA text u v ↔
      ((text.textOrImageOfText ∧ ¬text.incidental ∧ ¬text.logotype) →
        (LargeScale text → 4.5 ≤ contrastRatio u v) ∧
        (¬LargeScale text → 7 ≤ contrastRatio u v)) :=
  luminance_contrast_and_target_size_specification.2.2.2.2.2.2.1 text u v

private theorem nontext_of (context : NonTextContext) (u : ℝ) (adjacent : Set ℝ) :
    NonTextContrast context u adjacent ↔
      (((context.neededInterfaceOrState ∧ ¬context.interfaceException) →
        ∀ v ∈ adjacent, 3 ≤ contrastRatio u v) ∧
      ((context.neededGraphic ∧ ¬context.graphicException) →
        ∀ v ∈ adjacent, 3 ≤ contrastRatio u v)) :=
  luminance_contrast_and_target_size_specification.2.2.2.2.2.2.2.1 context u adjacent

private theorem targetAA_of (target : PointerTarget) (exceptions : TargetExceptions) :
    TargetAA target exceptions ↔
      (24 ≤ target.width ∧ 24 ≤ target.height) ∨ exceptions.spacing ∨
        exceptions.equivalent ∨ exceptions.inline ∨ exceptions.userAgentControl ∨
        exceptions.essential :=
  luminance_contrast_and_target_size_specification.2.2.2.2.2.2.2.2.1 target exceptions

private theorem targetAAA_of (target : PointerTarget) (exceptions : TargetExceptions) :
    TargetAAA target exceptions ↔
      (44 ≤ target.width ∧ 44 ≤ target.height) ∨ exceptions.equivalent ∨ exceptions.inline ∨
        exceptions.userAgentControl ∨ exceptions.essential :=
  luminance_contrast_and_target_size_specification.2.2.2.2.2.2.2.2.2.1 target exceptions

private theorem angle_of :
    0.505 < 24 * referencePixelAngleEstimate ∧ 24 * referencePixelAngleEstimate < 0.515 :=
  luminance_contrast_and_target_size_specification.2.2.2.2.2.2.2.2.2.2

private theorem ch10_low : ((⟨10, by norm_num⟩ : Fin 256).val : ℝ) / 255 ≤ 0.03928 := by
  norm_num

private theorem ch10_high : ((⟨10, by norm_num⟩ : Fin 256).val : ℝ) / 255 ≤ 0.04045 :=
  (threshold_of _).mp ch10_low

private theorem ch11_high : ¬ ((⟨11, by norm_num⟩ : Fin 256).val : ℝ) / 255 ≤ 0.04045 := by
  norm_num

private theorem ch11_low : ¬ ((⟨11, by norm_num⟩ : Fin 256).val : ℝ) / 255 ≤ 0.03928 :=
  mt (threshold_of _).mp ch11_high

private theorem black_luminance :
    relativeLuminance ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ∈
      Set.Icc (0 : ℝ) 1 :=
  luminance_of _ _ _

private theorem white_luminance :
    relativeLuminance ⟨255, by norm_num⟩ ⟨255, by norm_num⟩ ⟨255, by norm_num⟩ ∈
      Set.Icc (0 : ℝ) 1 :=
  luminance_of _ _ _

private theorem mid_luminance_mem :
    relativeLuminance ⟨128, by norm_num⟩ ⟨64, by norm_num⟩ ⟨200, by norm_num⟩ ∈
      Set.Icc (0 : ℝ) 1 :=
  luminance_of _ _ _

private theorem blackWhite_ratio : MeetsRatio 0 1 21 ∧ ¬ MeetsRatio 0 1 21.01 := by
  constructor
  · exact (meets_of 0 1 21).mpr (by norm_num)
  · rw [meets_of]
    norm_num

private theorem whiteBlack_ratio : MeetsRatio 1 0 21 ∧ ¬ MeetsRatio 1 0 21.01 := by
  constructor
  · exact (meets_of 1 0 21).mpr (by norm_num)
  · rw [meets_of]
    norm_num

private theorem gray_ratio : MeetsRatio 0.2 0.8 3.4 ∧ ¬ MeetsRatio 0.2 0.8 3.401 := by
  constructor
  · exact (meets_of 0.2 0.8 3.4).mpr (by norm_num)
  · rw [meets_of]
    norm_num

private theorem gray_contrast_mem : contrastRatio 0.2 0.8 ∈ Set.Icc (1 : ℝ) 21 :=
  contrast_of 0.2 0.8 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)

private theorem blackWhite_meets7 : MeetsRatio 0 1 7 := (meets_of 0 1 7).mpr (by norm_num)

private def smallText : TextContext := ⟨12, False, False, True, False, False⟩
private def headlineText : TextContext := ⟨20, False, False, True, False, False⟩
private def boldText : TextContext := ⟨14, True, False, True, False, False⟩
private def cjkText : TextContext := ⟨10, False, True, True, False, False⟩

private theorem small_notLarge : ¬ LargeScale smallText := by
  rw [large_of]
  change ¬ ((18 : ℝ) ≤ 12 ∨ (False ∧ (14 : ℝ) ≤ 12) ∨ False)
  norm_num

private theorem headline_large : LargeScale headlineText := by
  rw [large_of]
  refine Or.inl ?_
  change (18 : ℝ) ≤ 20
  norm_num

private theorem bold_large : LargeScale boldText := by
  rw [large_of]
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · change True
    trivial
  · change (14 : ℝ) ≤ 14
    norm_num

private theorem cjk_large : LargeScale cjkText := by
  rw [large_of]
  refine Or.inr (Or.inr ?_)
  change True
  trivial

private theorem smallText_AA : TextAA smallText 0 1 ↔ 4.5 ≤ contrastRatio 0 1 := by
  rw [textAA_of]
  simp only [small_notLarge]
  simp [smallText]

private theorem headlineText_AA :
    TextAA headlineText 0.2 0.8 ↔ 3 ≤ contrastRatio 0.2 0.8 := by
  rw [textAA_of]
  simp only [headline_large]
  simp [headlineText]

private theorem smallText_AAA : TextAAA smallText 0 1 ↔ 7 ≤ contrastRatio 0 1 := by
  rw [textAAA_of]
  simp only [small_notLarge]
  simp [smallText]

private theorem headlineText_AAA : TextAAA headlineText 0 1 ↔ 4.5 ≤ contrastRatio 0 1 := by
  rw [textAAA_of]
  simp only [headline_large]
  simp [headlineText]

private def incidentalText : TextContext := ⟨12, False, False, True, True, False⟩
private def logotypeText : TextContext := ⟨12, False, False, True, False, True⟩
private def nonText : TextContext := ⟨12, False, False, False, False, False⟩

private theorem smallText_gray_notAA : ¬ TextAA smallText 0.2 0.8 := by
  have h : ¬ 4.5 ≤ contrastRatio 0.2 0.8 := by
    change ¬ MeetsRatio 0.2 0.8 4.5
    rw [meets_of]
    norm_num
  rw [textAA_of]
  simp only [small_notLarge]
  simpa [smallText] using h

private theorem incidentalText_AA :
    TextAA incidentalText 0.2 0.8 ∧ ¬ MeetsRatio 0.2 0.8 4.5 := by
  constructor
  · rw [textAA_of]
    simp [incidentalText]
  · rw [meets_of]
    norm_num

private theorem smallText_gray_notAAA : ¬ TextAAA smallText 0.2 0.8 := by
  have h : ¬ 7 ≤ contrastRatio 0.2 0.8 := by
    change ¬ MeetsRatio 0.2 0.8 7
    rw [meets_of]
    norm_num
  rw [textAAA_of]
  simp only [small_notLarge]
  simpa [smallText] using h

private theorem incidentalText_AAA :
    TextAAA incidentalText 0.2 0.8 ∧ ¬ MeetsRatio 0.2 0.8 7 := by
  constructor
  · rw [textAAA_of]
    simp [incidentalText]
  · rw [meets_of]
    norm_num

private theorem logotypeText_exempt :
    TextAA logotypeText 0.2 0.8 ∧ TextAAA logotypeText 0.2 0.8 := by
  constructor
  · rw [textAA_of]
    simp [logotypeText]
  · rw [textAAA_of]
    simp [logotypeText]

private theorem nonText_exempt : TextAA nonText 0.2 0.8 ∧ TextAAA nonText 0.2 0.8 := by
  constructor
  · rw [textAA_of]
    simp [nonText]
  · rw [textAAA_of]
    simp [nonText]

private def uiContext : NonTextContext := ⟨True, False, False, True⟩
private def graphicContext : NonTextContext := ⟨False, True, True, False⟩

private theorem ui_contrast : NonTextContrast uiContext 0 {1} ↔ 3 ≤ contrastRatio 0 1 := by
  rw [nontext_of]
  simp [uiContext]

private theorem graphic_contrast :
    NonTextContrast graphicContext 0 {1} ↔ 3 ≤ contrastRatio 0 1 := by
  rw [nontext_of]
  simp [graphicContext]

private def exemptUIContext : NonTextContext := ⟨True, True, False, True⟩
private def exemptGraphicContext : NonTextContext := ⟨False, True, True, True⟩

private theorem ui_low_contrast_fails : ¬ NonTextContrast uiContext 0.2 {0.3} := by
  have h : ¬ 3 ≤ contrastRatio 0.2 0.3 := by
    change ¬ MeetsRatio 0.2 0.3 3
    rw [meets_of]
    norm_num
  rw [nontext_of]
  simpa [uiContext] using h

private theorem ui_low_contrast_exempt :
    NonTextContrast exemptUIContext 0.2 {0.3} ∧ ¬ MeetsRatio 0.2 0.3 3 := by
  constructor
  · rw [nontext_of]
    simp [exemptUIContext]
  · rw [meets_of]
    norm_num

private theorem graphic_low_contrast_fails : ¬ NonTextContrast graphicContext 0.2 {0.3} := by
  have h : ¬ 3 ≤ contrastRatio 0.2 0.3 := by
    change ¬ MeetsRatio 0.2 0.3 3
    rw [meets_of]
    norm_num
  rw [nontext_of]
  simpa [graphicContext] using h

private theorem graphic_low_contrast_exempt :
    NonTextContrast exemptGraphicContext 0.2 {0.3} ∧ ¬ MeetsRatio 0.2 0.3 3 := by
  constructor
  · rw [nontext_of]
    simp [exemptGraphicContext]
  · rw [meets_of]
    norm_num

private def bigTarget : PointerTarget := ⟨24, 30, by norm_num, by norm_num⟩
private def smallTarget : PointerTarget := ⟨20, 20, by norm_num, by norm_num⟩
private def largeTarget : PointerTarget := ⟨44, 50, by norm_num, by norm_num⟩
private def noExceptions : TargetExceptions := ⟨False, False, False, False, False⟩
private def spacingOnly : TargetExceptions := ⟨True, False, False, False, False⟩
private def equivalentOnly : TargetExceptions := ⟨False, True, False, False, False⟩

private theorem bigTarget_AA : TargetAA bigTarget noExceptions := by
  rw [targetAA_of]
  refine Or.inl ⟨?_, ?_⟩
  · change (24 : ℝ) ≤ 24
    norm_num
  · change (24 : ℝ) ≤ 30
    norm_num

private theorem smallTarget_spacing_AA : TargetAA smallTarget spacingOnly := by
  rw [targetAA_of]
  refine Or.inr (Or.inl ?_)
  change True
  trivial

private theorem smallTarget_noExc_notAA : ¬ TargetAA smallTarget noExceptions := by
  rw [targetAA_of]
  change ¬ (((24 : ℝ) ≤ 20 ∧ (24 : ℝ) ≤ 20) ∨ False ∨ False ∨ False ∨ False ∨ False)
  norm_num

private theorem largeTarget_AAA : TargetAAA largeTarget noExceptions := by
  rw [targetAAA_of]
  refine Or.inl ⟨?_, ?_⟩
  · change (44 : ℝ) ≤ 44
    norm_num
  · change (44 : ℝ) ≤ 50
    norm_num

private theorem smallTarget_equiv_AAA : TargetAAA smallTarget equivalentOnly := by
  rw [targetAAA_of]
  refine Or.inr (Or.inl ?_)
  change True
  trivial

private theorem smallTarget_spacing_notAAA : ¬ TargetAAA smallTarget spacingOnly := by
  rw [targetAAA_of]
  change ¬ (((44 : ℝ) ≤ 20 ∧ (44 : ℝ) ≤ 20) ∨ False ∨ False ∨ False ∨ False)
  norm_num

private theorem smallTarget_noExc_notAAA : ¬ TargetAAA smallTarget noExceptions := by
  rw [targetAAA_of]
  change ¬ (((44 : ℝ) ≤ 20 ∧ (44 : ℝ) ≤ 20) ∨ False ∨ False ∨ False ∨ False)
  norm_num

private theorem angle_value :
    0.021 < referencePixelAngleEstimate ∧ referencePixelAngleEstimate < 0.022 := by
  obtain ⟨hlo, hhi⟩ := angle_of
  constructor <;> linarith

private theorem angle_corollary :
    0.5 < 24 * referencePixelAngleEstimate ∧ 24 * referencePixelAngleEstimate < 0.52 := by
  obtain ⟨hlo, hhi⟩ := angle_of
  constructor <;> linarith

end MathlibExtTest.ComputerScience.WcagContrastAndTargetSize
