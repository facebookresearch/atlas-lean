/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.MaturationSelectionLimits
import Mathlib.Tactic.NormNum

/-! Regression checks for the three distinct stage equations and the selection scope. -/

open Set MeasureTheory

namespace DomainsTest.Biology.Demography.MaturationSelection

open Domains.Biology.Demography.MaturationSelection

private noncomputable def renewal (i : ℕ) : ℝ := if i = 0 then 3 / 4 else 5 / 8
private noncomputable def division (i : ℕ) : ℝ := if i = 0 then 1 / 2 else 1 / 4

private noncomputable def p (m : ℕ) : Parameters m where
  K := 2
  death := 1 / 3
  K_pos := by norm_num
  death_pos := by norm_num
  renewal i _ := renewal i
  division i _ := division i
  renewal_lipschitz i _ := ⟨0, (LipschitzWith.const (renewal i)).lipschitzOnWith⟩
  division_lipschitz i _ := ⟨0, (LipschitzWith.const (division i)).lipschitzOnWith⟩
  renewal_range i _ _ _ := by by_cases h : i = 0 <;> norm_num [renewal, h]
  division_range i _ _ _ := by by_cases h : i = 0 <;> norm_num [division, h]
  stem_highest i _ h _ _ := by norm_num [renewal, Nat.ne_of_gt h]

private def n (i : ℕ) : ℝ := if i = 0 then 2 else if i = 1 then 3 else 4

example : drift (p 0) (1 / 2) 0 n 0 = -1 / 4 ∧ drift (p 0) (1 / 2) 0 n 1 = 31 / 32 ∧
    drift (p 0) (1 / 2) 0 n 2 = -29 / 96 ∧ drift (p 0) (1 / 2) 0 n 3 = 0 := by
  norm_num [drift, p, renewal, division, n, selfNet, matureFlux]

-- In four stages, index two is still a progenitor and index three is mature.
example : drift (p 1) (1 / 2) 0 n 2 = 21 / 32 ∧ drift (p 1) (1 / 2) 0 n 3 = 1 / 24 ∧
    drift (p 1) (1 / 2) 0 n 4 = 0 := by
  norm_num [drift, p, renewal, division, n, selfNet, matureFlux]

example : threshold 2 (3 / 4) = 1 / 4 ∧
    selfNet (3 / 4) (1 / 2) (signal 2 (1 / 4)) = 0 ∧
    selfNet (5 / 8) (3 / 4) (signal 2 (1 / 4)) = -1 / 8 := by
  norm_num [threshold, selfNet, signal]

example : equilibriumThree (3 / 4) (5 / 8) (1 / 2) (1 / 4) (2 / 3) (1 / 3) (1 / 4) =
    (1 / 42, 2 / 7, 1 / 4) := by
  norm_num [equilibriumThree, matureFlux, selfNet]

-- A positive initial mass is not part of the large-deviation exponent.
example : clock 2 (fun _ => 1 / 2) 3 = 3 / 2 ∧
    stemProfile 7 (3 / 4) (1 / 2) 3 (3 / 2) (1 / 4) = 7 * Real.exp (-3 / 2) := by
  norm_num [clock, signal, intervalIntegral.integral_const, stemProfile, growthScore]

-- Even inferior progenitors tie in score at t=0; at positive time the
-- initially zero score separates, regardless of the different p values.
example : growthScore (5 / 8) (3 / 4) 0 0 = 0 ∧
    growthScore (3 / 4) (1 / 7) 3 2 = 0 ∧ growthScore (5 / 8) (3 / 4) 3 2 = -3 / 8 := by
  norm_num [growthScore]

-- Starting an integrated stage-ratio estimate with the ratio of density
-- suprema would use 1/2 here, below the true initial mass ratio 2/3.
example : traitMass (fun _ => 1) / traitMass (fun x => 1 + x) = 2 / 3 := by
  have hi : (∫ x in Icc (0 : ℝ) 1, (1 + x)) = 3 / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hp (x : ℝ) : HasDerivAt (fun y : ℝ => y + y ^ 2 / 2) (1 + x) x := by
      have h := hasDerivAt_id' x
      have hh := h.fun_add ((h.fun_mul h).div_const 2)
      convert hh using 1
      · funext y
        rw [pow_two]
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
      ((continuous_const.add continuous_id).intervalIntegrable 0 1)]
    norm_num
  unfold traitMass traits
  rw [hi, setIntegral_const, measureReal_def, Real.volume_Icc]
  norm_num

-- The nonlinear feedback of the average is not the average feedback.
example : (signal 1 0 + signal 1 2) / 2 = 2 / 3 ∧ signal 1 ((0 + 2) / 2) = 1 / 2 := by
  norm_num [signal]

-- Negative average net growth need not give a negative density-weighted
-- average. These two phases are a diagnostic, not a solution of the IDE.
example : selfNet (2 / 3) (1 / 2) ((1 + 1 / 2) / 2) = 0 ∧
    (selfNet (5 / 8) (1 / 2) 1 + selfNet (5 / 8) (1 / 2) (1 / 2)) / 2 = -1 / 32 ∧
    ((3 / 2) * selfNet (5 / 8) (1 / 2) 1 + selfNet (5 / 8) (1 / 2) (1 / 2)) / 2 = 0 := by
  norm_num [selfNet]

private noncomputable def tiedRenewal (x : ℝ) : ℝ :=
  3 / 4 - min (max 0 (x - 1 / 4)) |x - 3 / 4| / 8

-- A plateau and an isolated point tie in renewal, while the nearby inferior
-- phenotype is exponentially penalized even though the tied point is not.
example : tiedRenewal 0 = 3 / 4 ∧ tiedRenewal (1 / 4) = 3 / 4 ∧
    tiedRenewal (3 / 4) = 3 / 4 ∧ tiedRenewal (1 / 2) = 23 / 32 := by
  norm_num [tiedRenewal, min_def, max_def, abs_of_nonpos]

example : stemProfile 1 (tiedRenewal (1 / 2)) (1 / 2) 3 2 (1 / 4) /
    stemProfile 1 (tiedRenewal 0) (1 / 2) 3 2 (1 / 4) = Real.exp (-1 / 4) := by
  rw [stem_relative]
  norm_num [tiedRenewal, min_def, max_def, abs_of_nonpos, neg_div]

end DomainsTest.Biology.Demography.MaturationSelection
