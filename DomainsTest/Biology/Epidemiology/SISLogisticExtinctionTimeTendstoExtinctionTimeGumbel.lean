/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SISLogisticExtinctionTimeTendstoExtinctionTimeGumbel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Checks for the Gumbel limit of the SIS logistic extinction time -/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open WantedExt.Biology.Epidemiology.SISLogisticExtinctionTimeWanted

/-- The SIS logistic rate matrix is a rate matrix when the rates are nonnegative. -/
private theorem isRateMatrix_sis (N : ℕ) {lam mu : ℝ} (hl : 0 ≤ lam) (hm : 0 ≤ mu) :
    IsRateMatrix (sisRateMatrix N lam mu) := by
  have hb : ∀ i : Fin (N + 1), 0 ≤ lam * (i : ℝ) * (1 - (i : ℝ) / N) := by
    intro i
    have hi : (i : ℝ) / N ≤ 1 := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · simp [h0]
      · rw [div_le_one (by exact_mod_cast h0)]
        exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have : 0 ≤ 1 - (i : ℝ) / N := by linarith
    positivity
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp only [sisRateMatrix]
    split_ifs with h1 h2 h3
    · exact hb i
    · positivity
    · exact absurd h3.symm hij
    · exact le_rfl
  · set b := lam * (i : ℝ) * (1 - (i : ℝ) / N) with hbdef
    set d := mu * (i : ℝ) with hddef
    have key : ∀ j : Fin (N + 1), sisRateMatrix N lam mu i j =
        (if (j : ℕ) = (i : ℕ) + 1 then b else 0) + (if (j : ℕ) + 1 = (i : ℕ) then d else 0) +
        (if (j : ℕ) = (i : ℕ) then -(b + d) else 0) := by
      intro j
      simp only [sisRateMatrix, Fin.ext_iff]
      split_ifs <;> first | omega | ring
    simp only [key, sum_add_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) + 1 then b else 0),
      Fin.sum_univ_eq_sum_range (fun j => if j + 1 = (i : ℕ) then d else 0),
      Fin.sum_univ_eq_sum_range (fun j => if j = (i : ℕ) then -(b + d) else 0),
      sum_ite_eq', sum_ite_eq']
    have hi := i.isLt
    have h1 : (if (i : ℕ) + 1 ∈ range (N + 1) then b else 0) = b := by
      split_ifs with h
      · rfl
      · have hiN : (i : ℕ) = N := by simp only [Finset.mem_range] at h; omega
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · simp [hbdef, hiN, h0]
        · simp only [hbdef, hiN]
          rw [div_self (by exact_mod_cast h0.ne')]
          ring
    have h2 : (∑ j ∈ range (N + 1), if j + 1 = (i : ℕ) then d else 0) = d := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
      · simp [hddef, h0]
      · rw [sum_eq_single ((i : ℕ) - 1)]
        · rw [ite_eq_left (by omega)]
        · intro j _ hj
          rw [ite_eq_right (by omega)]
        · intro h
          simp only [Finset.mem_range] at h
          omega
    rw [h1, h2, ite_eq_left (by simp only [Finset.mem_range]; omega)]
    ring

/-- Constant rates `λ = 1`, `μ = 2`, started from the full population. -/
private theorem gumbel_constant (w : ℝ) :
    Tendsto (fun N : ℕ => (ctmcInputMeasure (isRateMatrix_sis N zero_le_one zero_le_two)).real
      {ω | (2 - 1) * (extinctionTime N 1 2 (Fin.last N) ω).toReal - centring N 1 2 N ≤ w})
      atTop (𝓝 (Real.exp (-Real.exp (-w)))) := by
  have h := tendsto_extinctionTime_gumbel (fun _ => 1) (fun _ => 2) Fin.last
    (fun N => isRateMatrix_sis N zero_le_one zero_le_two)
    ⟨1, 2, one_pos, Eventually.of_forall fun N => by norm_num⟩
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr fun N => by norm_num)
    (tendsto_natCast_atTop_atTop.congr fun N => by norm_num) w
  simpa [gumbelCDF] using h

example (w : ℝ) :
    Tendsto (fun N : ℕ => (ctmcInputMeasure (isRateMatrix_sis N zero_le_one zero_le_two)).real
      {ω | (2 - 1) * (extinctionTime N 1 2 (Fin.last N) ω).toReal - centring N 1 2 N ≤ w})
      atTop (𝓝 (Real.exp (-Real.exp (-w)))) :=
  gumbel_constant w

/-- At `w = 0` the limit is `exp (-1)`: the centred extinction time is nonpositive with limiting
probability `1 / e`. -/
example :
    Tendsto (fun N : ℕ => (ctmcInputMeasure (isRateMatrix_sis N zero_le_one zero_le_two)).real
      {ω | (2 - 1) * (extinctionTime N 1 2 (Fin.last N) ω).toReal - centring N 1 2 N ≤ 0})
      atTop (𝓝 (Real.exp (-1))) := by
  simpa using gumbel_constant 0

/-- Constant rates, started from half of the population. -/
example (w : ℝ) :
    Tendsto (fun N : ℕ => (ctmcInputMeasure (isRateMatrix_sis N zero_le_one zero_le_two)).real
      {ω | (2 - 1) * (extinctionTime N 1 2 ⟨N / 2, by omega⟩ ω).toReal -
        centring N 1 2 (N / 2) ≤ w})
      atTop (𝓝 (Real.exp (-Real.exp (-w)))) := by
  have h := tendsto_extinctionTime_gumbel (fun _ => 1) (fun _ => 2)
    (fun N => ⟨N / 2, by omega⟩) (fun N => isRateMatrix_sis N zero_le_one zero_le_two)
    ⟨1, 2, one_pos, Eventually.of_forall fun N => by norm_num⟩
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr fun N => by norm_num)
    ((tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop two_ne_zero)).congr
      fun N => by norm_num) w
  simpa [gumbelCDF] using h

/-- A gap `μ - λ = N ^ (-1/4)` shrinking to `0`, started from the full population: here
`(μ - λ) √N = N ^ (1/4)` and `x₀ (μ - λ) = N ^ (3/4)`. -/
example (w : ℝ) :
    Tendsto (fun N : ℕ => (ctmcInputMeasure (isRateMatrix_sis N zero_le_one
      (by positivity : (0 : ℝ) ≤ 1 + (N : ℝ) ^ (-(1 / 4) : ℝ)))).real
      {ω | (1 + (N : ℝ) ^ (-(1 / 4) : ℝ) - 1) *
          (extinctionTime N 1 (1 + (N : ℝ) ^ (-(1 / 4) : ℝ)) (Fin.last N) ω).toReal -
        centring N 1 (1 + (N : ℝ) ^ (-(1 / 4) : ℝ)) N ≤ w})
      atTop (𝓝 (Real.exp (-Real.exp (-w)))) := by
  have hpos : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < N :=
    (eventually_ge_atTop 1).mono fun N h => by exact_mod_cast h
  have hgap : Tendsto (fun N : ℕ => (1 + (N : ℝ) ^ (-(1 / 4) : ℝ) - 1) * Real.sqrt N)
      atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [hpos] with N hN
    simp only [Function.comp_apply, add_sub_cancel_left]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    norm_num
  have hinit : Tendsto (fun N : ℕ => (((Fin.last N : Fin (N + 1)) : ℕ) : ℝ) *
      (1 + (N : ℝ) ^ (-(1 / 4) : ℝ) - 1)) atTop atTop := by
    refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [hpos] with N hN
    simp only [Function.comp_apply, Fin.val_last, add_sub_cancel_left]
    rw [show (N : ℝ) * (N : ℝ) ^ (-(1 / 4) : ℝ) = (N : ℝ) ^ ((1 : ℝ) + -(1 / 4)) by
      rw [Real.rpow_add hN, Real.rpow_one]]
    norm_num
  have hbdd : ∃ c C : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c ≤ (fun _ : ℕ => (1 : ℝ)) N ∧
      (fun _ : ℕ => (1 : ℝ)) N ≤ C ∧ c ≤ 1 + (N : ℝ) ^ (-(1 / 4) : ℝ) ∧
      1 + (N : ℝ) ^ (-(1 / 4) : ℝ) ≤ C := by
    refine ⟨1, 2, one_pos, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : (-(1 / 4) : ℝ) ≤ 0)
    have h3 : 0 ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := by positivity
    refine ⟨le_rfl, by norm_num, by linarith, by linarith⟩
  have h := tendsto_extinctionTime_gumbel (fun _ => 1)
    (fun N => 1 + (N : ℝ) ^ (-(1 / 4) : ℝ)) Fin.last
    (fun N => isRateMatrix_sis N zero_le_one (by positivity)) hbdd hgap hinit w
  simpa [gumbelCDF] using h
