/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂

/-!
# Common eventual bounds with positive vaccination

The test uses carrying capacity `2`, transmission and removal rates `1`, period `1`, and
vaccination fraction `(1 - exp (-1)) / 2`. It derives a common positive lower bound, a common
positive upper bound, and a solution-dependent eventual entry time for every positive solution.
-/

open Real Filter
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂

example :
    let P : Params := ⟨2, 1, 1, 0⟩
    let p := (1 - exp (-1)) / 2
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ S I : ℝ → ℝ, P.IsSolution 1 p S I →
      (∀ t, 0 ≤ t → 0 ≤ S t) → (∀ t, 0 ≤ t → 0 ≤ I t) → 0 < S 0 → 0 < I 0 →
      ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → c ≤ S t ∧ S t ≤ C ∧ c ≤ I t ∧ I t ≤ C := by
  dsimp only
  let P : Params := ⟨2, 1, 1, 0⟩
  have he : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hp0 : 0 < (1 - exp (-1)) / 2 := by linarith
  have hp₂ : (1 - exp (-1)) / 2 < P.p₂ 1 := by
    norm_num [P, Params.p₂, Params.criticalLevel]
  obtain ⟨c₁, c₂, C₁, C₂, hc₁, hc₂, h⟩ :=
    Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂.permanent_of_lt_p₂
      P (T := 1) (p := (1 - exp (-1)) / 2) (by norm_num [P]) (by norm_num [P])
      (by norm_num [P]) (by norm_num [P, Params.criticalLevel]) (by norm_num) hp0 hp₂
  refine ⟨min c₁ c₂, max (max C₁ C₂) 1, lt_min hc₁ hc₂,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro S I hsol hS hI hS0 hI0
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h S I hsol hS hI hS0 hI0)
  refine ⟨max t₀ 0, le_max_right _ _, ?_⟩
  intro t ht
  obtain ⟨hs, hS', hi, hI'⟩ := ht₀ t ((le_max_left t₀ 0).trans ht)
  exact ⟨(min_le_left _ _).trans hs,
    hS'.trans ((le_max_left _ _).trans (le_max_left _ _)),
    (min_le_right _ _).trans hi,
    hI'.trans ((le_max_right _ _).trans (le_max_left _ _))⟩

end DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂
