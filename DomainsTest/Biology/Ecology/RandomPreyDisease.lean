/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RandomPreyDiseaseAttractor
import Mathlib.Tactic.NormNum

/-! Regression checks with unequal conversion and mortality rates. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace DomainsTest.Biology.Ecology.RandomPreyDisease

open Domains.Biology.Ecology.RandomPreyDisease

private noncomputable def p : Rates :=
  ⟨1, 1 / 4, 2, 3, 2, 4, 7, 1 / 144, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private noncomputable def band : RecruitmentRange :=
  ⟨2, 1 / 2, by norm_num, by norm_num, by norm_num⟩

private def f : State → ℝ := Prod.fst
private def g : State → ℝ := fun x => x.2.2

example : field p f g 3 (2, 3, 4) = (-17 / 2, -63 / 2, 755 / 9) := by
  norm_num [field, p, f, g]

example : siField p 3 (2, 3) = (-1 / 2, -15 / 2) := by
  norm_num [siField, p]

example : mass p 2 (3, 2, 1) = 15 ∧ mass p 4 (3, 2, 1) = 21 := by
  norm_num [p, mass]

example : lower band = 1 ∧ upper band = 3 ∧ upperMass p band = 12 ∧
    lowerMass p band 0 = 1 / 7 ∧ lowerMass p band 12 = 0 := by
  norm_num [lower, upper, upperMass, lowerMass, band, p, min_def, max_def]

-- The loss rate in the mass bound can be the predator mortality, not always μ;
-- the susceptible weight can be γ, not always the infected conversion rate.
private noncomputable def alternateRates : Rates := { p with
  gamma := 6
  gamma_pos := by norm_num
  delta1 := 1 / 2
  delta1_pos := by norm_num
}

example : upperMass alternateRates band = 36 := by
  norm_num [alternateRates, upperMass, upper, band, p, min_def, max_def]

example : (3, 0, 0) ∈ region p band 0 ∧ (3, 0, 1) ∉ region p band 0 ∧
    (0, 0, 0) ∉ region p band 0 := by
  norm_num [region, viable, mass, lowerMass, upperMass, lower, upper, band, p, min_def, max_def]

example : (3, 1 / 6) ∈ siRegion p band (1 / 6) ∧
    (3, 1 / 5) ∉ siRegion p band (1 / 6) := by
  norm_num [siRegion, lower, upper, band, p]

private noncomputable def response : Responses where
  f := f
  g := g
  local_f _ _ := ⟨univ, Filter.univ_mem, 1, LipschitzWith.prod_fst.lipschitzOnWith⟩
  local_g _ _ := by
    have h₁ : LipschitzWith 1 (Prod.snd : State → ℝ × ℝ) := LipschitzWith.prod_snd
    have h₂ : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) := LipschitzWith.prod_snd
    have h : LipschitzWith 1 ((Prod.snd : ℝ × ℝ → ℝ) ∘ (Prod.snd : State → ℝ × ℝ)) := by
      simpa only [one_mul] using h₂.comp h₁
    refine ⟨univ, Filter.univ_mem, 1, ?_⟩
    exact h.lipschitzOnWith
  f_nonneg _ h := h.1
  g_nonneg _ h := h.2.2
  f_s _ h := h
  f_i _ _ := le_rfl
  f_p _ _ := le_rfl
  g_s _ _ := le_rfl
  g_i _ _ := le_rfl
  g_p _ h := h
  f_zero _ _ _ _ := rfl
  g_zero _ _ _ _ := rfl
  f_pos _ h := h

example : extinctionRate p response 3 = 1 ∧ extinctionRate p response 2 = 5 / 2 ∧
    extinctionRate p response (7 / 2) = 0 := by
  norm_num [extinctionRate, p, response, f, min_def]

example : (field p response.f response.g 3 (2, 3, 0)).2.2 = 0 := by
  norm_num [field, p, response, f, g]

-- The flow may have no variation at all; a nonzero allowed amplitude is only a bound.
private noncomputable def θ : NoiseFlow Unit where
  law := Measure.dirac ()
  probability := inferInstance
  shift _ := id
  measurable_shift := measurable_snd
  shift_zero _ := rfl
  shift_add _ _ _ := rfl
  preserving _ := MeasurePreserving.id _

private noncomputable def recruitment : BoundedRecruitment θ where
  band := band
  recruitment _ := 3
  measurable_recruitment := measurable_const
  range _ := by norm_num [band, lower, upper]
  continuous_path _ := continuous_const

example : susceptibleEquilibrium recruitment p () = 3 := by
  rw [susceptibleEquilibrium_constant recruitment p () 3 (fun _ => rfl)]
  norm_num [p]

end DomainsTest.Biology.Ecology.RandomPreyDisease
