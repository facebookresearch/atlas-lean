/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.AutocatalyticZymogenActivation

/-!
Tests for the quasi-steady-state error bound in autocatalytic zymogen activation: concrete
evaluations of `qss_error_sq_le` in both branches (`e₀ ≤ z₀` and `z₀ < e₀`), with rate
constants chosen so that `φ`, `λ_Z`, `h⁻` at the initial point, and `ε` are all rational.
-/

namespace DomainsTest.Biology.AutocatalyticZymogenActivation

open WantedExt.Biology.AutocatalyticZymogenActivationWanted
open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- First branch (`e₀ < z₀`): with `k₁ = 2`, `k₋₁ = k₂ = 1`, `z₀ = 3`, `e₀ = 1`, every
solution with `(w(0), c(0)) = (1, 0)` satisfies `(c(t) - h⁻(w(t)))² ≤ e⁻⁶ᵗ + 4/225`.
Here `K_M = 1`, `φ = 3`, `λ_Z = 1`, `h⁻(1) = 1`, and `ε = 2/15`. -/
theorem qss_bound_excess_zymogen (w c : ℝ → ℝ) (t : ℝ)
    (hsol : IsReducedSolution 2 1 1 3 1 w c)
    (h00 : (w 0, c 0) = (1, 0)) (ht : 0 ≤ t) :
    (c t - lowerNullcline 1 3 1 (w t)) ^ 2 ≤ Real.exp (-6 * t) + 4 / 225 := by
  have hKM : michaelisConstant 2 1 1 = 1 := by
    unfold michaelisConstant
    norm_num
  have h9 : Real.sqrt 9 = 3 := by
    have h : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [← h, Real.sqrt_sq (by norm_num)]
  have hphi : phi 1 3 1 = 3 := by
    unfold phi
    simp only [show (1 : ℝ) ≤ 3 from by norm_num, ite_true]
    have harg : (1 : ℝ) * (1 + 2 * (3 + 1)) = 9 := by norm_num
    rw [harg]
    exact h9
  have hlam : lambdaZ 1 3 1 = 1 := by
    unfold lambdaZ
    simp only [show (1 : ℝ) < 3 from by norm_num, ite_true]
    have harg : (1 : ℝ) * (1 + 2 * (3 + 1)) = 9 := by norm_num
    rw [harg, h9]
    norm_num
  have heps : singularPerturbationParameter 2 1 1 3 1 = 2 / 15 := by
    unfold singularPerturbationParameter
    rw [hKM]
    change (3 + 1) / (1 + (3 + 1)) * ((1 / 2) / phi 1 3 1) = 2 / 15
    rw [hphi]
    norm_num
  have hw0 : w 0 = 1 := congrArg Prod.fst h00
  have hc0 : c 0 = 0 := congrArg Prod.snd h00
  have hh : lowerNullcline 1 3 1 (w 0) = 1 := by
    rw [hw0]
    unfold lowerNullcline
    have harg2 : ((1 : ℝ) + (3 + 1)) ^ 2 - 4 * (1 + 1) * (3 - 1) = 9 := by norm_num
    rw [harg2, h9]
    norm_num
  have hV0 : (c 0 - lowerNullcline 1 3 1 (w 0)) ^ 2 = 1 := by
    rw [hc0, hh]
    norm_num
  have hinit : (w 0, c 0) ∈ refinedRegion (michaelisConstant 2 1 1) 3 1 := by
    rw [h00, hKM]
    unfold refinedRegion physicalRegion
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change (0 : ℝ) ≤ 1
      norm_num
    · change (0 : ℝ) ≤ 0
      norm_num
    · change (0 : ℝ) ≤ (3 + 1) / 2
      norm_num
    · change (0 : ℝ) ≤ 1 + 1
      norm_num
    · change (0 : ℝ) ≤ 3 - 1
      norm_num
    · change (0 : ℝ) ≤ lambdaZ 1 3 1
      rw [hlam]
      norm_num
  have hmain := qss_error_sq_le 2 1 1 3 1 w c (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hsol hinit t ht
  rw [hKM] at hmain
  change (c t - lowerNullcline 1 3 1 (w t)) ^ 2 ≤
    (c 0 - lowerNullcline 1 3 1 (w 0)) ^ 2 * Real.exp (-(2 * phi 1 3 1) * t) +
      (singularPerturbationParameter 2 1 1 3 1) ^ 2 * (lambdaZ 1 3 1) ^ 2 at hmain
  rw [hphi, hlam, heps, hV0] at hmain
  have hfin : 1 * Real.exp (-(2 * 3) * t) + (2 / 15) ^ 2 * 1 ^ 2
      = Real.exp (-6 * t) + 4 / 225 := by
    rw [one_mul]
    congr 1
    · congr 1
      ring
    · norm_num
  rw [hfin] at hmain
  exact hmain

/-- Second branch (`z₀ < e₀`): with `k₁ = k₂ = 1`, `k₋₁ = 5`, `z₀ = 3/2`, `e₀ = 7/2`,
every solution with `(w(0), c(0)) = (0, 0)` satisfies
`(c(t) - h⁻(w(t)))² ≤ (1/4) e⁻¹⁰ᵗ + 1/1936`. Here `K_M = 6`, `φ = 10`, `λ_Z = 1/2`,
`h⁻(0) = 1/2`, and `ε = 1/22`. -/
theorem qss_bound_excess_enzyme (w c : ℝ → ℝ) (t : ℝ)
    (hsol : IsReducedSolution 1 5 1 (3 / 2) (7 / 2) w c)
    (h00 : (w 0, c 0) = (0, 0)) (ht : 0 ≤ t) :
    (c t - lowerNullcline 6 (3 / 2) (7 / 2) (w t)) ^ 2 ≤
      1 / 4 * Real.exp (-10 * t) + 1 / 1936 := by
  have hKM : michaelisConstant 1 5 1 = 6 := by
    unfold michaelisConstant
    norm_num
  have h100 : Real.sqrt 100 = 10 := by
    have h : (10 : ℝ) ^ 2 = 100 := by norm_num
    rw [← h, Real.sqrt_sq (by norm_num)]
  have hphi : phi 6 (3 / 2) (7 / 2) = 10 := by
    unfold phi
    simp only [show ¬((7 / 2 : ℝ) ≤ 3 / 2) from by norm_num, ite_false]
    have harg : ((6 : ℝ) + (3 / 2 + 7 / 2)) ^ 2 - 4 * (7 / 2) * (3 / 2) = 100 := by
      norm_num
    rw [harg]
    exact h100
  have hlam : lambdaZ 6 (3 / 2) (7 / 2) = 1 / 2 := by
    unfold lambdaZ
    simp only [show ¬((7 / 2 : ℝ) < 3 / 2) from by norm_num, ite_false]
    have harg : ((6 : ℝ) + (3 / 2 + 7 / 2)) ^ 2 - 4 * (7 / 2) * (3 / 2) = 100 := by
      norm_num
    rw [harg, h100]
    norm_num
  have heps : singularPerturbationParameter 1 5 1 (3 / 2) (7 / 2) = 1 / 22 := by
    unfold singularPerturbationParameter
    rw [hKM]
    change (3 / 2 + 7 / 2) / (6 + (3 / 2 + 7 / 2)) * ((1 / 1) / phi 6 (3 / 2) (7 / 2))
      = 1 / 22
    rw [hphi]
    norm_num
  have hw0 : w 0 = 0 := congrArg Prod.fst h00
  have hc0 : c 0 = 0 := congrArg Prod.snd h00
  have hh : lowerNullcline 6 (3 / 2) (7 / 2) (w 0) = 1 / 2 := by
    rw [hw0]
    unfold lowerNullcline
    have harg0 : ((6 : ℝ) + (3 / 2 + 7 / 2)) ^ 2 - 4 * (7 / 2 + 0) * (3 / 2 - 0)
        = 100 := by
      norm_num
    rw [harg0, h100]
    norm_num
  have hV0 : (c 0 - lowerNullcline 6 (3 / 2) (7 / 2) (w 0)) ^ 2 = 1 / 4 := by
    rw [hc0, hh]
    norm_num
  have hinit : (w 0, c 0)
      ∈ refinedRegion (michaelisConstant 1 5 1) (3 / 2) (7 / 2) := by
    rw [h00, hKM]
    unfold refinedRegion physicalRegion
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change (0 : ℝ) ≤ 0
      norm_num
    · change (0 : ℝ) ≤ 0
      norm_num
    · change (0 : ℝ) ≤ (3 / 2 + 7 / 2) / 2
      norm_num
    · change (0 : ℝ) ≤ 7 / 2 + 0
      norm_num
    · change (0 : ℝ) ≤ 3 / 2 - 0
      norm_num
    · change (0 : ℝ) ≤ lambdaZ 6 (3 / 2) (7 / 2)
      rw [hlam]
      norm_num
  have hmain := qss_error_sq_le 1 5 1 (3 / 2) (7 / 2) w c (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hsol hinit t ht
  rw [hKM] at hmain
  change (c t - lowerNullcline 6 (3 / 2) (7 / 2) (w t)) ^ 2 ≤
    (c 0 - lowerNullcline 6 (3 / 2) (7 / 2) (w 0)) ^ 2 *
      Real.exp (-(1 * phi 6 (3 / 2) (7 / 2)) * t) +
      (singularPerturbationParameter 1 5 1 (3 / 2) (7 / 2)) ^ 2 *
        (lambdaZ 6 (3 / 2) (7 / 2)) ^ 2 at hmain
  rw [hphi, hlam, heps, hV0] at hmain
  have hfin : 1 / 4 * Real.exp (-(1 * 10) * t) + (1 / 22) ^ 2 * (1 / 2) ^ 2
      = 1 / 4 * Real.exp (-10 * t) + 1 / 1936 := by
    congr 1
    · congr 1
      congr 1
      ring
    · norm_num
  rw [hfin] at hmain
  exact hmain

end DomainsTest.Biology.AutocatalyticZymogenActivation
