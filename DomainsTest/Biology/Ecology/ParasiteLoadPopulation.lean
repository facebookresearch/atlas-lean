/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.ParasiteLoadPopulation

/-!
# Tests for the parasite load population model

Witnesses for the declarations of `Domains.Biology.Ecology.ParasiteLoadPopulation` with the model
without events (`b = d = 0`), with zero drift, diffusion, jump intensity and reinfection rates,
`κ = δ_{1/2}` and the laws `𝔍 = 𝔓 = δ_1`:

* the model satisfies Assumption EU and the assumptions on the laws, so the hypotheses of the
  statements are satisfiable;
* the founder is born at time `0` with the load `x₀`, the lifetimes are infinite and no other cell
  is ever born.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
open Domains.Biology.Ecology.ParasiteLoadPopulation

namespace DomainsTest.Biology.Ecology.ParasiteLoadPopulation

/-- The model without events. -/
noncomputable def quiet : Model where
  b := 0
  d := 0
  κ := Measure.dirac (1 / 2)
  jump := 0
  reservoir := Measure.dirac 1
  lysis := Measure.dirac 1
  g := fun _ => 0
  σ := fun _ => 0
  p := fun _ => 0
  lam := fun _ => 0
  r := fun _ => 0

theorem quiet_κ : quiet.κ = Measure.dirac (1 / 2 : ℝ) := rfl

theorem quiet_reservoir : quiet.reservoir = Measure.dirac (1 : ℝ) := rfl

theorem quiet_lysis : quiet.lysis = Measure.dirac (1 : ℝ) := rfl

/-- The model without events satisfies Assumption EU. -/
example : quiet.Assumptions where
  p_lipschitz R := ⟨0, by simp [quiet]⟩
  p_mono := monotoneOn_const
  p_zero := rfl
  g_cont := continuousOn_const
  g_zero := rfl
  g_modulus n := ⟨0, by simp [quiet]⟩
  σ_holder R := ⟨0, by simp [quiet]⟩
  σ_zero := rfl
  jump_support := by simp [quiet]
  jump_integrable := by simp [quiet]
  r_cont := continuousOn_const
  r_mono := monotoneOn_const
  r_bdd := ⟨0, by simp [quiet]⟩
  r_zero := rfl
  lam_cont := continuousOn_const
  lam_nonneg x _ := le_rfl
  reservoir_prob := ⟨by rw [quiet_reservoir]; infer_instance, by
    rw [quiet_reservoir, Measure.dirac_apply' _ measurableSet_Iio]; simp⟩
  reservoir_mean := by
    rw [quiet_reservoir, lintegral_dirac' _ (by fun_prop)]; simp
  lysis_prob := ⟨by rw [quiet_lysis]; infer_instance, by
    rw [quiet_lysis, Measure.dirac_apply' _ measurableSet_Iio]; simp⟩
  lysis_mean := by
    rw [quiet_lysis, lintegral_dirac' _ (by fun_prop)]; simp
  κ_prob := ⟨by rw [quiet_κ]; infer_instance, by
    rw [quiet_κ, Measure.dirac_apply' _ measurableSet_Ioo.compl]
    norm_num⟩
  κ_symm := by
    have hm : Measurable (fun θ : ℝ => 1 - θ) := measurable_const.sub measurable_id
    have h := Measure.map_dirac' hm (1 / 2 : ℝ)
    rw [quiet_κ, h]
    norm_num
  κ_log := by
    have hm : Measurable (fun θ : ℝ => ENNReal.ofReal (-Real.log θ)) := by fun_prop
    rw [quiet_κ, lintegral_dirac' _ hm]
    simp

variable {E Ω : Type*} [MeasurableSpace E] (x₀ : ℝ≥0∞) (D : Drivers E Ω)
  (Φ : ℝ≥0∞ → ℝ≥0 → E → Path)

/-- The founder is born at time `0` with the load `x₀`. -/
example (ω : Ω) : Population.data quiet x₀ D Φ [] ω = (0, x₀) := rfl

/-- Without events the lifetimes are infinite. -/
example (a : Cell) (ω : Ω) : Population.lifetime quiet D a ω = ⊤ := by
  simp [Population.lifetime, quiet]

/-- Without events no daughter is ever born. -/
example (c : Bool) (ω : Ω) : Population.birth quiet x₀ D Φ [c] ω = ⊤ := by
  simp [Population.birth, Population.data, Population.lifetime, quiet]

end DomainsTest.Biology.Ecology.ParasiteLoadPopulation
