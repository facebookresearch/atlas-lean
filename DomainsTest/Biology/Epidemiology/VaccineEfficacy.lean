/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.VaccineEfficacy
import Mathlib.Tactic.NormNum

/-! # Regressions for vaccine efficacy as one minus the incidence rate ratio -/

set_option autoImplicit false

open Set
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace Domains.Biology.Epidemiology.VaccineEfficacy.Tests

/-! ### Values of the vaccine efficacy -/

/-- Equal rates: no effect. -/
example : vaccineEfficacy 3 3 = 0 := by norm_num [vaccineEfficacy]

/-- No vaccine-arm incidence: complete protection. -/
example : vaccineEfficacy 0 3 = 1 := vaccineEfficacy_zero_left 3

/-- A vaccine-arm rate twice the control rate gives `-1`, a value below `0` in the range. -/
example : vaccineEfficacy 2 1 = -1 := by norm_num [vaccineEfficacy]

/-- The convention at `rp = 0`: the formula gives `1`. -/
example : vaccineEfficacy 5 0 = 1 := by simp [vaccineEfficacy]

/-- `-1` is in the range on the parameter space, `2` is not. -/
example : (-1 : ℝ) ∈ (fun θ : ℝ × ℝ => vaccineEfficacy θ.1 θ.2) '' (Ici 0 ×ˢ Ioi 0) ∧
    (2 : ℝ) ∉ (fun θ : ℝ × ℝ => vaccineEfficacy θ.1 θ.2) '' (Ici 0 ×ˢ Ioi 0) := by
  rw [image_vaccineEfficacy]
  norm_num

/-- `1` is in the range on the parameter space but not on the restricted one. -/
example : (1 : ℝ) ∈ (fun θ : ℝ × ℝ => vaccineEfficacy θ.1 θ.2) '' (Ici 0 ×ˢ Ioi 0) ∧
    (1 : ℝ) ∉ (fun θ : ℝ × ℝ => vaccineEfficacy θ.1 θ.2) '' (Ioi 0 ×ˢ Ioi 0) := by
  rw [image_vaccineEfficacy, image_vaccineEfficacy_Ioi]
  norm_num

/-! ### The BNT162b2 trial

Polack et al. (2020), Table 2: `8` cases in `2.214` thousand person-years in the vaccine arm and
`162` cases in `2.222` thousand person-years in the placebo arm. -/

/-- The estimate `1 - (8 / 2.214) / (162 / 2.222)` rounds to the reported `95.0%`. -/
example : 0.9495 < vaccineEfficacy ((8 : ℕ) / 2.214) ((162 : ℕ) / 2.222) ∧
    vaccineEfficacy ((8 : ℕ) / 2.214) ((162 : ℕ) / 2.222) < 0.9505 := by
  norm_num [vaccineEfficacy]

/-- With the control rate `162 / 2.222`, it maximizes the likelihood written in the
parametrization by the vaccine efficacy. -/
example : IsMaxOn
    (fun ψ : ℝ × ℝ => poissonLik ((1 - ψ.1) * ψ.2 * 2.214) 8 * poissonLik (ψ.2 * 2.222) 162)
    (Iic 1 ×ˢ Ioi 0) (vaccineEfficacy ((8 : ℕ) / 2.214) ((162 : ℕ) / 2.222), (162 : ℕ) / 2.222) := by
  rw [isMaxOn_likelihood_vaccineEfficacy_iff (by norm_num) (by norm_num) 8 (by norm_num)
    (vaccineEfficacy_estimate_le_one (by norm_num) (by norm_num) 8 162) (by norm_num)]
  exact ⟨rfl, rfl⟩

/-- The pair `(0.95, 162 / 2.222)` is not a maximizer: the estimate is not exactly `0.95`. -/
example : ¬ IsMaxOn
    (fun ψ : ℝ × ℝ => poissonLik ((1 - ψ.1) * ψ.2 * 2.214) 8 * poissonLik (ψ.2 * 2.222) 162)
    (Iic 1 ×ˢ Ioi 0) (0.95, (162 : ℕ) / 2.222) := by
  rw [isMaxOn_likelihood_vaccineEfficacy_iff (by norm_num) (by norm_num) 8 (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [vaccineEfficacy]

/-- On the restricted parameter space the likelihood of the trial has a maximizer. -/
example : ∃ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    IsMaxOn (fun θ : ℝ × ℝ => poissonLik (θ.1 * 2.214) 8 * poissonLik (θ.2 * 2.222) 162)
      (Ioi 0 ×ˢ Ioi 0) θ :=
  (exists_isMaxOn_likelihood_Ioi_iff (by norm_num) (by norm_num) 8 162).mpr
    ⟨by norm_num, by norm_num⟩

/-! ### No case in the vaccine arm -/

/-- The boundary estimate is `1`. -/
example : vaccineEfficacy ((0 : ℕ) / 2.214) ((162 : ℕ) / 2.222) = 1 :=
  (vaccineEfficacy_estimate_eq_one_iff (by norm_num) (by norm_num) 0 (by norm_num)).mpr rfl

/-- On the restricted parameter space the likelihood has no maximizer. -/
example : ¬ ∃ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    IsMaxOn (fun θ : ℝ × ℝ => poissonLik (θ.1 * 2.214) 0 * poissonLik (θ.2 * 2.222) 162)
      (Ioi 0 ×ˢ Ioi 0) θ := by
  rw [exists_isMaxOn_likelihood_Ioi_iff (by norm_num) (by norm_num)]
  norm_num

/-- With no case in either arm there is no maximizer on the restricted space either. -/
example : ¬ ∃ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    IsMaxOn (fun θ : ℝ × ℝ => poissonLik (θ.1 * 2.214) 0 * poissonLik (θ.2 * 2.222) 0)
      (Ioi 0 ×ˢ Ioi 0) θ := by
  rw [exists_isMaxOn_likelihood_Ioi_iff (by norm_num) (by norm_num)]
  norm_num

end Domains.Biology.Epidemiology.VaccineEfficacy.Tests
