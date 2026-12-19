/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polychromatic deviation from Beer's law

A detector that sums the transmitted power of two wavelengths, each obeying the Beer–Lambert law,
records an absorbance that `polychromatic_absorbance` computes: it is Beer's law `ε b C` when the
two molar absorptivities are equal, and strictly smaller than `ε' b C` when `ε' > ε''`.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.PolychromaticBeerLaw

/-- **Polychromatic deviation from Beer's law.** Let a beam of two wavelengths with incident
powers `P₀' > 0` and `P₀'' > 0` cross a sample of path length `b > 0` holding one analyte with
molar absorptivities `ε'` and `ε''` at the two wavelengths (any real numbers; the physical ones
are nonnegative). At concentration `C`, let each
wavelength obey the Beer–Lambert law, with transmitted powers `P_T'(C) = P₀' · 10^(-ε' b C)` and
`P_T''(C) = P₀'' · 10^(-ε'' b C)`, and let the measured absorbance be
`A(C) = -log₁₀ ((P_T'(C) + P_T''(C)) / (P₀' + P₀''))`. Then:

1. for every `C ≥ 0`,
   `A(C) = -log₁₀ ((P₀' · 10^(-ε' b C) + P₀'' · 10^(-ε'' b C)) / (P₀' + P₀''))`;
2. if `ε' = ε''`, then `A(C) = ε' b C` for every `C ≥ 0`;
3. if `ε' > ε''` and `C > 0`, then `A(C) < ε' b C`.

The powers of `10` are real powers.

Source: D. Harvey, *Instrumental Analysis* (LibreTexts, page modified 2023-02-22), Section 13.2
"Beer's Law", subsection "Instrumental Limitations to Beer's Law", Eq. IL1 and the paragraph
after Eq. IL2. -/
theorem polychromatic_absorbance {P₀' P₀'' b ε' ε'' : ℝ} (hP' : 0 < P₀') (hP'' : 0 < P₀'')
    (hb : 0 < b) :
    let PT' : ℝ → ℝ := fun C => P₀' * (10 : ℝ) ^ (-(ε' * b * C))
    let PT'' : ℝ → ℝ := fun C => P₀'' * (10 : ℝ) ^ (-(ε'' * b * C))
    let A : ℝ → ℝ := fun C => -Real.logb 10 ((PT' C + PT'' C) / (P₀' + P₀''))
    (∀ C : ℝ, 0 ≤ C → A C = -Real.logb 10
      ((P₀' * (10 : ℝ) ^ (-(ε' * b * C)) + P₀'' * (10 : ℝ) ^ (-(ε'' * b * C))) /
        (P₀' + P₀''))) ∧
    (ε' = ε'' → ∀ C : ℝ, 0 ≤ C → A C = ε' * b * C) ∧
    (ε'' < ε' → ∀ C : ℝ, 0 < C → A C < ε' * b * C) := by
  intro PT' PT'' A
  have hsum : 0 < P₀' + P₀'' := by linarith
  refine ⟨fun C _ => rfl, fun heq C _ => ?_, fun hlt C hC => ?_⟩
  · -- Equal absorptivities: the ratio is `10^(-ε' b C)`.
    have hratio : (PT' C + PT'' C) / (P₀' + P₀'') = (10 : ℝ) ^ (-(ε' * b * C)) := by
      simp only [PT', PT'', heq]
      field_simp
    simp only [A, hratio]
    rw [Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
  · -- Unequal absorptivities: the second wavelength is attenuated less.
    have hlt' : -(ε' * b * C) < -(ε'' * b * C) := by
      have : ε'' * b * C < ε' * b * C := by
        have := mul_lt_mul_of_pos_right hlt hb
        exact mul_lt_mul_of_pos_right this hC
      linarith
    have hpow : (10 : ℝ) ^ (-(ε' * b * C)) < (10 : ℝ) ^ (-(ε'' * b * C)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt'
    have hpos : 0 < (10 : ℝ) ^ (-(ε' * b * C)) := Real.rpow_pos_of_pos (by norm_num) _
    have hratio : (10 : ℝ) ^ (-(ε' * b * C)) < (PT' C + PT'' C) / (P₀' + P₀'') := by
      rw [lt_div_iff₀ hsum]
      simp only [PT', PT'']
      nlinarith
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hpos hratio
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    simp only [A]
    linarith

end Domains.Biology.Biochemistry.PolychromaticBeerLaw
