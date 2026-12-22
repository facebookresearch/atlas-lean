/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.VariableDurationCapacity

open InformationTheory Real

-- A binary alphabet of unit-duration symbols has normalizing root exactly one.
example : ∃ b : ℝ, b = 1 ∧ (∑ _ : Bool, (2:ℝ)^(-b * 1)) = 1 := by
  obtain ⟨b, _, hn, h, _⟩ := variable_duration_capacity (fun _ : Bool => (1:ℝ)) (by simp)
  refine ⟨b, (h 1 ?_).symm, hn⟩
  norm_num [Real.rpow_neg_one]

-- Durations `1, 2, 2`: the root is `b = 1` and the optimal law is `q = (1/2, 1/4, 1/4)`, whose
-- entropy and mean duration are both `3/2`. The root is attained at `q`, and a point mass has a
-- strictly smaller rate.
private def dur : Fin 3 → ℝ := ![1, 2, 2]
private noncomputable def qOpt : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

private theorem two_pow_dur (i : Fin 3) : (2:ℝ) ^ (-1 * dur i) = qOpt i := by
  fin_cases i <;> norm_num [dur, qOpt, Real.rpow_neg, Real.rpow_two]

example :
    let rate := fun p : Fin 3 → ℝ => (∑ i, -(p i * logb 2 (p i))) / ∑ i, p i * dur i
    rate qOpt = 1 ∧ rate ![1, 0, 0] < 1 := by
  intro rate
  obtain ⟨b, _, hn, huniq, hbound⟩ :=
    variable_duration_capacity dur (by intro i; fin_cases i <;> norm_num [dur])
  have hb : b = 1 := (huniq 1 (by
    rw [Fin.sum_univ_three, two_pow_dur, two_pow_dur, two_pow_dur]; norm_num [qOpt])).symm
  subst hb
  have hq := hbound qOpt (by intro i; fin_cases i <;> norm_num [qOpt])
    (by simp [qOpt, Fin.sum_univ_three]; norm_num)
  have hp := hbound ![1, 0, 0] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three])
  refine ⟨(hq.2.mpr fun i => (two_pow_dur i).symm), lt_of_le_of_ne hp.1 fun h => ?_⟩
  have := hp.2.mp h 1
  rw [two_pow_dur] at this
  norm_num [qOpt] at this

-- A single symbol of any positive duration has root `0`, attained by its only law.
example (c : ℝ) (hc : 0 < c) :
    ∃ b : ℝ, b = 0 ∧ (∑ _ : Unit, -((1:ℝ) * logb 2 1)) / (∑ _ : Unit, (1:ℝ) * c) = b := by
  obtain ⟨b, _, hn, huniq, hbound⟩ := variable_duration_capacity (fun _ : Unit => c) (fun _ => hc)
  have hb : b = 0 := (huniq 0 (by simp)).symm
  refine ⟨b, hb, (hbound (fun _ => 1) (fun _ => zero_le_one) (by simp)).2.mpr fun _ => ?_⟩
  simp [hb]
