/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.InverseAckermann
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Growth of the Davenport–Schinzel inverse Ackermann hierarchy

Each fixed row tends to infinity, and each successor row is bounded by a ceiling logarithm.
These bounds imply that each successor row is little-o of its predecessor.

The growth comparisons are the exercises at the end of the definition in *Computational
Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, p. 138.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

public section

open Filter
open scoped Asymptotics

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

private theorem level_le_half (k n : ℕ) :
    inverseAckermannLevel k n ≤ (n + 1) / 2 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      by_cases hn : n ≤ 1
      · rw [inverseAckermannLevel_succ_of_le_one k hn]
        exact Nat.zero_le _
      have hp := ih n
      rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
      by_cases hm : inverseAckermannLevel k n ≤ 1
      · rw [inverseAckermannLevel_succ_of_le_one k hm]
        omega
      have hr := ihn (inverseAckermannLevel k n) (by omega)
      omega

private theorem level_succ_le_clog (k n : ℕ) :
    inverseAckermannLevel (k + 1) n ≤ Nat.clog 2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · rw [inverseAckermannLevel_succ_of_le_one k hn]
      exact Nat.zero_le _
    have hp := level_le_half k n
    rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
    calc
      1 + inverseAckermannLevel (k + 1) (inverseAckermannLevel k n) ≤
          1 + Nat.clog 2 (inverseAckermannLevel k n) :=
        Nat.add_le_add_left (ih _ (by omega)) 1
      _ ≤ 1 + Nat.clog 2 ((n + 1) / 2) :=
        Nat.add_le_add_left (Nat.clog_mono_right 2 hp) 1
      _ = Nat.clog 2 n := by
        have harg : (n + 2 - 1) / 2 = (n + 1) / 2 := by omega
        rw [Nat.clog_of_one_lt (n := n) (by decide : 1 < 2) (by omega), harg,
          Nat.add_comm]

private theorem level_tendsto (k : ℕ) :
    Tendsto (inverseAckermannLevel k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  induction k with
  | zero =>
    intro b
    refine ⟨2 * b, fun n hn ↦ ?_⟩
    rw [inverseAckermannLevel_zero]
    omega
  | succ k ih =>
    intro b
    induction b with
    | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    | succ b ihb =>
      obtain ⟨N, hN⟩ := ihb
      obtain ⟨M, hM⟩ := ih N
      refine ⟨max M 2, fun n hn ↦ ?_⟩
      have hnM : M ≤ n := (le_max_left _ _).trans hn
      have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
      have hb := hN _ (hM n hnM)
      rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
      omega

private theorem clog_isLittleO :
    (fun n : ℕ ↦ (Nat.clog 2 n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hlog := (Real.isLittleO_logb_id_atTop (b := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hone := (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [((hlog.add hone).bound hc), eventually_ge_atTop 1] with n hn hn1
  have hnonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
  have hceil : (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
    rw [← Real.natCeil_logb_natCast]
    exact (Nat.ceil_lt_add_one hnonneg).le
  change ‖Real.logb 2 (n : ℝ) + 1‖ ≤ c * ‖(n : ℝ)‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hceil.trans hn

/-- For each fixed `k`, the source's row `k + 2` is little-o of row `k + 1` as the natural input
`t` tends to infinity. Both values are regarded as real numbers. -/
public theorem inverseAckermannLevel_succ_isLittleO (k : ℕ) :
    (fun t : ℕ ↦ (inverseAckermannLevel (k + 1) t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) := by
  have h := ((Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).natCast_atTop.add
    clog_isLittleO).comp_tendsto (level_tendsto k)
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  filter_upwards [h.bound hc, eventually_gt_atTop 1] with n hn hn1
  have hb : inverseAckermannLevel (k + 1) n ≤ 1 + Nat.clog 2 (inverseAckermannLevel k n) := by
    rw [inverseAckermannLevel_succ_of_one_lt k hn1]
    exact Nat.add_le_add_left (level_succ_le_clog k _) 1
  have hb' : (inverseAckermannLevel (k + 1) n : ℝ) ≤
      1 + (Nat.clog 2 (inverseAckermannLevel k n) : ℝ) := by exact_mod_cast hb
  change ‖1 + (Nat.clog 2 (inverseAckermannLevel k n) : ℝ)‖ ≤
    c * ‖(inverseAckermannLevel k n : ℝ)‖ at hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using hb'.trans hn

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
