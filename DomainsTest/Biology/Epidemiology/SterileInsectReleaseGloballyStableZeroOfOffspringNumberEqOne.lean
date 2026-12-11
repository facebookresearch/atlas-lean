/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of critical extinction stability

For the parameters `criticalParams`, whose offspring number is one, the theorem bounds each
component uniformly and makes the total population converge to zero. The male-only trajectories
`r * exp (-t)` witness the solution hypothesis: three initial males exercise the convergence
conclusion, and initial males below `δ` exercise the stability bound.

Source: P.-A. Bliman, *Basic offspring number and robust feedback design for the biological
control of vectors by sterile insect release technique*, Proc. 2025 European Control Conference
(ECC); preprint arXiv:2410.23729v2, Section III-A, Theorem 1.
-/

open Filter Topology Real Set

namespace DomainsTest.Biology.Epidemiology
namespace SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne

open Domains.Biology.Epidemiology.SterileInsectRelease
open Domains.Biology.Epidemiology.SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne

private noncomputable def criticalParams : Params where
  βE := 4
  K := 1
  νE := 1
  ν := 1 / 2
  δE := 1
  δM := 1
  δF := 1
  δs := 1
  γ := 1
  βE_pos := by norm_num
  K_pos := by norm_num
  νE_pos := by norm_num
  ν_pos := by norm_num
  ν_lt_one := by norm_num
  δE_pos := by norm_num
  δM_pos := by norm_num
  δF_pos := by norm_num
  δs_pos := by norm_num
  γ_pos := by norm_num

private lemma critical_number : offspringNumber criticalParams = 1 := by
  norm_num [offspringNumber, criticalParams]

example (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ E M F : ℝ → ℝ,
    IsSolution criticalParams E M F → E 0 + M 0 + F 0 < δ → ∀ t, 0 ≤ t →
      E t < ε ∧ M t < ε ∧ F t < ε := by
  obtain ⟨δ, hδ, hbound⟩ := (globallyStable_zero_of_offspringNumber_eq_one critical_number).1 ε hε
  refine ⟨δ, hδ, fun E M F hs hinit t ht => ?_⟩
  have h := hbound E M F hs hinit t ht
  obtain ⟨_, _, _, hE, hM, hF⟩ := hs t ht
  exact ⟨by linarith, by linarith, by linarith⟩

example (E M F : ℝ → ℝ) (hs : IsSolution criticalParams E M F) :
    Tendsto (fun t => E t + M t + F t) atTop (𝓝 0) := by
  obtain ⟨hE, hM, hF⟩ := (globallyStable_zero_of_offspringNumber_eq_one critical_number).2 E M F hs
  simpa using (hE.add hM).add hF

private lemma male_trajectory (r : ℝ) (hr : 0 ≤ r) :
    IsSolution criticalParams (fun _ => 0) (fun t => r * exp (-t)) (fun _ => 0) := by
  intro t _ht
  have hM := (((hasDerivAt_id t).neg).exp).const_mul r
  refine ⟨?_, ?_, ?_, le_rfl, ?_, le_rfl⟩
  · simpa [aquaticField] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · simpa [maleField, criticalParams] using hM.hasDerivWithinAt
  · simpa [femaleField] using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · exact mul_nonneg hr (exp_pos _).le

example : Tendsto (fun t : ℝ => 3 * exp (-t)) atTop (𝓝 0) :=
  ((globallyStable_zero_of_offspringNumber_eq_one critical_number).2 _ _ _
    (male_trajectory 3 (by norm_num))).2.1

example : ∃ δ > 0, ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ, 0 ≤ t →
    r * exp (-t) < 1 := by
  obtain ⟨δ, hδ, hbound⟩ := (globallyStable_zero_of_offspringNumber_eq_one critical_number).1 1
    (by norm_num)
  refine ⟨δ, hδ, fun r hr hinit t ht => ?_⟩
  simpa using hbound _ _ _ (male_trajectory r hr.le) (by simpa using hinit) t ht

end SterileInsectReleaseGloballyStableZeroOfOffspringNumberEqOne
end DomainsTest.Biology.Epidemiology
