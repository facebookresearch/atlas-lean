/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.ClonalSelfRenewal.Limits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Asymmetric and tied-clone checks of the self-renewal model -/

open Domains.Biology.Demography.ClonalSelfRenewal
open Filter Set
open scoped Topology

private def testRates : Rates := ⟨3, 5, 2⟩

-- Feedback acts on the renewal term before the compartment split.
example : signal testRates (1 / 2) = 1 / 2 ∧
    growth testRates (3 / 4) (1 / 2) = -3 / 4 ∧
    production testRates (3 / 4) (1 / 2) = 15 / 4 := by
  norm_num [signal, growth, production, testRates]

-- Only the global mature mass enters the common clock; the time exponent also has -p*t.
example : clock testRates (fun _ => 1 / 2) 4 = 12 ∧
    dividing testRates (3 / 4) 2 12 4 = 2 * Real.exp (-3) := by
  norm_num [clock, signal, dividing, testRates]

-- With no dividing cells, the initial mature profile is multiplied by the death exponential.
example : mature testRates (fun _ => 1 / 2) (3 / 4) 0 7 2 = 7 * Real.exp (-10) := by
  simp [mature, dividing, testRates, mul_comm]
  norm_num

private def forcedRates : Rates := ⟨3, 1, 2⟩

-- Constant positive dividing cells feed the mature population, not just its initial mass.
example (t : ℝ) :
    mature forcedRates (fun _ => 1 / 4) (3 / 4) 2 7 t = 6 + Real.exp (-t) := by
  have hclock (s : ℝ) : clock forcedRates (fun _ => 1 / 4) s = 4 * s := by
    norm_num [clock, signal, forcedRates, intervalIntegral.integral_const]
    ring
  have hu (s : ℝ) : dividing forcedRates (3 / 4) 2
      (clock forcedRates (fun _ => 1 / 4) s) s = 2 := by
    rw [hclock, dividing]
    have h : 3 / 4 * (4 * s) - forcedRates.p * s = 0 := by
      norm_num [forcedRates]
      ring
    rw [h, Real.exp_zero, mul_one]
  simp_rw [mature, hu]
  norm_num [production, signal, forcedRates]
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    _ = 6 * (Real.exp (-t) * Real.exp t) + Real.exp (-t) := by ring
    _ = _ := by rw [hexp, mul_one]

-- Nonunit rates distinguish d/p from p/d and the two equilibrium masses.
example : matureEq testRates (3 / 4) = 1 / 4 ∧ dividingEq testRates (3 / 4) = 5 / 12 := by
  norm_num [matureEq, dividingEq, testRates]

-- At the critical renewal fraction the growth gap can close as the feedback mass vanishes.
example : growth testRates (1 / 2) 0 = 0 ∧ growth testRates (1 / 2) (1 / 2) = -3 / 2 := by
  norm_num [growth, signal, testRates]

private noncomputable def traits : Fin 3 → ℝ := ![3 / 4, 3 / 4, 1 / 2]
private def initialMasses : Fin 3 → ℝ := ![2, 3, 5]

-- Initially even the slower clone contributes to normalization; the tied maxima are not equal mass.
example : cloneShare traits initialMasses (3 / 4) 0 0 = 1 / 5 := by
  norm_num [cloneShare, relativeWeight, traits, initialMasses, Fin.sum_univ_three]

-- Complete finite concentration preserves both tied winners and their unequal initial shares.
example : Tendsto (fun t => cloneShare traits initialMasses (3 / 4) t 0) atTop (𝓝 (2 / 5)) ∧
    Tendsto (fun t => cloneShare traits initialMasses (3 / 4) t 1) atTop (𝓝 (3 / 5)) ∧
    Tendsto (fun t => cloneShare traits initialMasses (3 / 4) t 2) atTop (𝓝 0) := by
  have ha (i : Fin 3) : traits i ≤ 3 / 4 := by
    fin_cases i <;> norm_num [traits]
  have hm : 0 < ∑ j, if traits j = 3 / 4 then initialMasses j else 0 := by
    norm_num [traits, initialMasses, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · convert cloneShare_tendsto traits initialMasses (3 / 4) ha hm 0 using 1
    norm_num [traits, initialMasses, Fin.sum_univ_three]
  · convert cloneShare_tendsto traits initialMasses (3 / 4) ha hm 1 using 1
    norm_num [traits, initialMasses, Fin.sum_univ_three]
  · convert cloneShare_tendsto traits initialMasses (3 / 4) ha hm 2 using 1
    norm_num [traits, initialMasses, Fin.sum_univ_three]

-- The inverse Jacobian uses absolute value, and the share is normalized by both weights.
example : firstPeakShare 2 3 (-2) = 4 / 7 ∧ firstPeakShare 2 3 0 = 0 := by
  norm_num [firstPeakShare]

-- Unlike the printed unsigned square, the corrected inverse sends each side to itself.
example : signedSquare (-1 / 2) = -1 / 4 ∧ signedSquare (1 / 2) = 1 / 4 := by
  norm_num [signedSquare]

-- The mature plateau uses the dividing seed, with mature mass as its normalization numerator.
example (H : Habitat) (a f : ℝ → ℝ) (A x : ℝ) (hx : x ∈ peaks H a A)
    (hm : mass H (plateauSeed H a f A) = 4) (hf : f x = 2) :
    plateauDensity H a f A (matureEq testRates (3 / 4)) x = 1 / 8 := by
  simp [plateauDensity, plateauSeed, hx, hm, hf, matureEq, testRates] at *
  norm_num
