/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Contrast and pointer-target requirements in WCAG 2.2

These predicates express the cited version's conformance criteria. Scope and exception
arguments are facts established under the corresponding success criterion, rather than
permissions to waive a requirement. They do not model an individual reader's acuity or
predict an abrupt change in legibility at a contrast threshold.
-/

namespace WCAG22

-- Named proofs of the `Nat.AtLeastTwo` side conditions of the real numerals below, so that the
-- public definitions mention these public theorems rather than private auxiliary proofs.
public theorem atLeastTwo_three : Nat.AtLeastTwo 3 := ⟨by decide⟩
public theorem atLeastTwo_seven : Nat.AtLeastTwo 7 := ⟨by decide⟩
public theorem atLeastTwo_fourteen : Nat.AtLeastTwo 14 := ⟨by decide⟩
public theorem atLeastTwo_eighteen : Nat.AtLeastTwo 18 := ⟨by decide⟩
public theorem atLeastTwo_twentyFour : Nat.AtLeastTwo 24 := ⟨by decide⟩
public theorem atLeastTwo_fortyFour : Nat.AtLeastTwo 44 := ⟨by decide⟩
public theorem atLeastTwo_twoHundredFiftyFive : Nat.AtLeastTwo 255 := ⟨by decide⟩

attribute [local instance 2000] atLeastTwo_three atLeastTwo_seven atLeastTwo_fourteen
  atLeastTwo_eighteen atLeastTwo_twentyFour atLeastTwo_fortyFour atLeastTwo_twoHundredFiftyFive

/-- Normalize and linearize one eight-bit sRGB channel (WCAG 2.2, relative luminance): for a
code $c \in \{0, \dots, 255\}$ with $c_s = c / 255$, the value is $c_s / 12.92$ if
$c_s \le 0.04045$ and $((c_s + 0.055) / 1.055)^{2.4}$ otherwise, with a real exponent. -/
public noncomputable def linearChannel (channel : Fin 256) : ℝ :=
  let normalized : ℝ := (channel.val : ℝ) / 255
  if normalized ≤ 0.04045 then normalized / 12.92
  else Real.rpow ((normalized + 0.055) / 1.055) 2.4

/-- Relative luminance of an eight-bit sRGB colour (WCAG 2.2, relative luminance):
$0.2126 R + 0.7152 G + 0.0722 B$, where $R$, $G$ and $B$ are the red, green and blue channels
linearized by `linearChannel`. -/
public noncomputable def relativeLuminance (red green blue : Fin 256) : ℝ :=
  0.2126 * linearChannel red + 0.7152 * linearChannel green + 0.0722 * linearChannel blue

/-- The contrast ratio of two luminances $u$ and $v$ is
$(\max(u, v) + 0.05) / (\min(u, v) + 0.05)$, independent of which one is the foreground; when
$\min(u, v) = -0.05$ the denominator is $0$ and the value is $0$. WCAG 2.2 defines the contrast
ratio as $(L_1 + 0.05) / (L_2 + 0.05)$, with $L_1$ and $L_2$ the relative luminances of the
lighter and the darker colour. -/
public noncomputable def contrastRatio (u v : ℝ) : ℝ :=
  (max u v + 0.05) / (min u v + 0.05)

/-- Compare the exact contrast ratio, before any rounding for display; equality passes. -/
public def MeetsRatio (u v required : ℝ) : Prop :=
  required ≤ contrastRatio u v

/-- Text or an image of text, with source-defined scope facts and size in points.
`equivalentLargeCJK` means the equivalent large-scale size for a Chinese, Japanese or Korean
font, including the applicable weight; it is not a universal numeric point-size rule. -/
public structure TextContext where
  pointSize : ℝ
  bold : Prop
  equivalentLargeCJK : Prop
  textOrImageOfText : Prop
  incidental : Prop
  logotype : Prop

/-- WCAG 2.2's large-scale text: a size of at least 18 point, or at least 14 point and bold,
or the equivalent large size of a Chinese, Japanese or Korean font (`equivalentLargeCJK`). -/
public def LargeScale (text : TextContext) : Prop :=
  18 ≤ text.pointSize ∨ (text.bold ∧ 14 ≤ text.pointSize) ∨ text.equivalentLargeCJK

/-- WCAG 2.2 SC 1.4.3 (AA): for text or an image of text that is neither incidental nor a
logotype, the contrast ratio of $u$ and $v$ is at least $3$ for large-scale text and at least
$4.5$ otherwise. -/
public def TextAA (text : TextContext) (u v : ℝ) : Prop :=
  (text.textOrImageOfText ∧ ¬text.incidental ∧ ¬text.logotype) →
    (LargeScale text → MeetsRatio u v 3) ∧ (¬LargeScale text → MeetsRatio u v 4.5)

/-- WCAG 2.2 SC 1.4.6 (AAA): for text or an image of text that is neither incidental nor a
logotype, the contrast ratio of $u$ and $v$ is at least $4.5$ for large-scale text and at least
$7$ otherwise. -/
public def TextAAA (text : TextContext) (u v : ℝ) : Prop :=
  (text.textOrImageOfText ∧ ¬text.incidental ∧ ¬text.logotype) →
    (LargeScale text → MeetsRatio u v 4.5) ∧ (¬LargeScale text → MeetsRatio u v 7)

/-- SC 1.4.11 scope and exception facts, established separately for interface information
and graphics. Each exception applies only to its corresponding class of information. -/
public structure NonTextContext where
  neededInterfaceOrState : Prop
  interfaceException : Prop
  neededGraphic : Prop
  graphicException : Prop

/-- WCAG 2.2 SC 1.4.11: for user-interface components and states (`neededInterfaceOrState`)
outside their exception, and for graphical objects (`neededGraphic`) outside theirs, the
contrast ratio of $u$ with every adjacent colour $v$ is at least $3$. -/
public def NonTextContrast (context : NonTextContext) (u : ℝ) (adjacent : Set ℝ) : Prop :=
  ((context.neededInterfaceOrState ∧ ¬context.interfaceException) →
    ∀ v ∈ adjacent, MeetsRatio u v 3) ∧
  ((context.neededGraphic ∧ ¬context.graphicException) →
    ∀ v ∈ adjacent, MeetsRatio u v 3)

/-- A pointer target's width and height, both measured in CSS pixels. -/
public structure PointerTarget where
  width : ℝ
  height : ℝ
  width_nonneg : 0 ≤ width
  height_nonneg : 0 ≤ height

/-- Exception facts for the success criterion being assessed. For example, `equivalent`
requires an alternative control satisfying that criterion's size requirement. The other
flags likewise mean its complete source-defined exception, including spacing geometry.
SC 2.5.5 has no spacing exception, so `TargetAAA` ignores `spacing`. -/
public structure TargetExceptions where
  spacing : Prop
  equivalent : Prop
  inline : Prop
  userAgentControl : Prop
  essential : Prop

/-- SC 2.5.8 (AA): both dimensions reach 24 CSS pixels, or a listed exception applies. -/
public def TargetAA (target : PointerTarget) (exceptions : TargetExceptions) : Prop :=
  (24 ≤ target.width ∧ 24 ≤ target.height) ∨ exceptions.spacing ∨ exceptions.equivalent ∨
    exceptions.inline ∨ exceptions.userAgentControl ∨ exceptions.essential

/-- SC 2.5.5 (AAA): both dimensions reach 44 CSS pixels, with its own exceptions. -/
public def TargetAAA (target : PointerTarget) (exceptions : TargetExceptions) : Prop :=
  (44 ≤ target.width ∧ 44 ≤ target.height) ∨ exceptions.equivalent ∨ exceptions.inline ∨
    exceptions.userAgentControl ∨ exceptions.essential

/-- The WCAG 2.2 glossary's visual angle of a reference pixel, about $0.0213$ degrees, taken
here as exactly $0.0213$. This is a nominal estimate, not an exact physical angle of a pixel on
an arbitrary display. -/
public noncomputable def referencePixelAngleEstimate : ℝ := 0.0213

/-- **WCAG 2.2 relative luminance, contrast, and target-size specification.** The sRGB
formula gives luminance in `[0, 1]`; valid luminances give contrast in `[1, 21]`.
The remaining clauses characterize the unrounded ratio test and the conditional AA/AAA
text, non-text, and pointer-target criteria. The angle calculation places 24 nominal
reference pixels in the rounding interval for approximately 0.51 degrees; it asserts no
exact physical-angle identity or measurement error bound.

The pre-May-2021 linearization threshold was 0.03928. Both thresholds select the same
branch on eight-bit channels, so the change has no effect on this channel domain.
Scope, adjacent colours, and exceptions must be supplied according to each cited criterion;
these predicates assess those individual criteria, not complete WCAG conformance or acuity.

Source: W3C, *Web Content Accessibility Guidelines (WCAG) 2.2*, Recommendation,
12 December 2024, https://www.w3.org/TR/2024/REC-WCAG22-20241212/,
glossary entries relative luminance, contrast ratio, large scale (text), and CSS pixel;
SC 1.4.3, 1.4.6, 1.4.11, 2.5.5, and 2.5.8. The sRGB linearization is from
IEC 61966-2-1:1999, *Default RGB colour space — sRGB*. -/
public theorem_wanted luminance_contrast_and_target_size_specification :
    (∀ channel : Fin 256,
      ((channel.val : ℝ) / 255 ≤ 0.03928 ↔ (channel.val : ℝ) / 255 ≤ 0.04045)) ∧
    (∀ red green blue : Fin 256, relativeLuminance red green blue ∈ Set.Icc 0 1) ∧
    (∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
      contrastRatio u v ∈ Set.Icc 1 21) ∧
    (∀ u v required : ℝ, MeetsRatio u v required ↔
      required ≤ (max u v + 0.05) / (min u v + 0.05)) ∧
    (∀ text : TextContext, LargeScale text ↔
      18 ≤ text.pointSize ∨ (text.bold ∧ 14 ≤ text.pointSize) ∨ text.equivalentLargeCJK) ∧
    (∀ (text : TextContext) (u v : ℝ), TextAA text u v ↔
      ((text.textOrImageOfText ∧ ¬text.incidental ∧ ¬text.logotype) →
        (LargeScale text → 3 ≤ contrastRatio u v) ∧
        (¬LargeScale text → 4.5 ≤ contrastRatio u v))) ∧
    (∀ (text : TextContext) (u v : ℝ), TextAAA text u v ↔
      ((text.textOrImageOfText ∧ ¬text.incidental ∧ ¬text.logotype) →
        (LargeScale text → 4.5 ≤ contrastRatio u v) ∧
        (¬LargeScale text → 7 ≤ contrastRatio u v))) ∧
    (∀ (context : NonTextContext) (u : ℝ) (adjacent : Set ℝ),
      NonTextContrast context u adjacent ↔
        (((context.neededInterfaceOrState ∧ ¬context.interfaceException) →
          ∀ v ∈ adjacent, 3 ≤ contrastRatio u v) ∧
        ((context.neededGraphic ∧ ¬context.graphicException) →
          ∀ v ∈ adjacent, 3 ≤ contrastRatio u v))) ∧
    (∀ (target : PointerTarget) (exceptions : TargetExceptions), TargetAA target exceptions ↔
      (24 ≤ target.width ∧ 24 ≤ target.height) ∨ exceptions.spacing ∨ exceptions.equivalent ∨
        exceptions.inline ∨ exceptions.userAgentControl ∨ exceptions.essential) ∧
    (∀ (target : PointerTarget) (exceptions : TargetExceptions), TargetAAA target exceptions ↔
      (44 ≤ target.width ∧ 44 ≤ target.height) ∨ exceptions.equivalent ∨ exceptions.inline ∨
        exceptions.userAgentControl ∨ exceptions.essential) ∧
    (0.505 < 24 * referencePixelAngleEstimate ∧ 24 * referencePixelAngleEstimate < 0.515)

end WCAG22
