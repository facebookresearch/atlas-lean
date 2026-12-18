/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasispeciesLongGenomeMoranInfiniteBasins
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tests for the basins of the infinite deterministic Moran quasispecies model, for `a = 1` and
the fitness `f = (9, 1/2, 4, 1, 1, …)`, whose index set is `I(f) = {0, 2}`: the orbit started in
class `1` lies in the basin of `ρ²` (with `i⁻ = 0`) and converges to it coordinatewise and in
`ℓ¹`; the orbit started in class `0` converges to `ρ⁰` and not to `ρ²`; the orbit started in
class `3` lies in no basin and every coordinate tends to `0`. -/

open Filter Topology

namespace DomainsTest.Biology.Dynamics.QuasispeciesLongGenomeMoranInfiniteBasins

open Domains.Biology.Dynamics.QuasispeciesLongGenome
open WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted

/-- The fitness `(9, 1/2, 4, 1, 1, …)`. -/
noncomputable def fit (k : ℕ) : ℝ :=
  if k = 0 then 9 else if k = 1 then 1 / 2 else if k = 2 then 4 else 1

/-- The orbit of the infinite deterministic Moran map with fitness `f` and parameter `a`. -/
noncomputable def orbit (f : ℕ → ℝ) (a : ℝ) (y₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => y₀
  | n + 1 => fun k => (∑ i ∈ Finset.range (k + 1), orbit f a y₀ n i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) / ∑' i, orbit f a y₀ n i * f i

/-- The probability vector concentrated on class `c`. -/
noncomputable def delta (c : ℕ) (k : ℕ) : ℝ := if k = c then 1 else 0

theorem fit_ge (k : ℕ) (hk : 3 ≤ k) : fit k = 1 := by
  simp [fit, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]

theorem fit_pos (k : ℕ) : 0 < fit k := by
  unfold fit
  split_ifs <;> norm_num

theorem fit_max (k : ℕ) (hk : 0 < k) : fit k < fit 0 := by
  unfold fit
  split_ifs <;> first | omega | norm_num

theorem fit_lim : Tendsto fit atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨3, fun k hk => (fit_ge k hk).symm⟩)

theorem one_lt_mul_exp {c : ℝ} (hc : 4 ≤ c) : 1 < c * Real.exp (-1) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
  have := Real.exp_one_lt_d9
  linarith

/-- The strict records from the right of `fit` are `0` and `2`. -/
theorem fit_strict {i : ℕ} (hi : ∀ j, i < j → fit j < fit i) : i = 0 ∨ i = 2 := by
  by_contra h
  push Not at h
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · have hi1 : i = 1 := by omega
    subst hi1
    have := hi 2 (by norm_num)
    norm_num [fit] at this
  · have := hi (i + 1) (by omega)
    rw [fit_ge _ h3, fit_ge _ (by omega)] at this
    exact lt_irrefl _ this

/-- `I(f) = {0, 2}`. -/
theorem mem_recordSet_fit (j : ℕ) : j ∈ recordSet fit 1 ↔ j = 0 ∨ j = 2 := by
  constructor
  · exact fun h => fit_strict h.2
  · rintro (rfl | rfl)
    · refine ⟨one_lt_mul_exp (by norm_num [fit]), fun j hj => ?_⟩
      exact fit_max j hj
    · refine ⟨one_lt_mul_exp (by norm_num [fit]), fun j hj => ?_⟩
      rw [fit_ge j hj]
      norm_num [fit]

theorem delta_nonneg (c k : ℕ) : 0 ≤ delta c k := by
  unfold delta
  split_ifs <;> norm_num

theorem hasSum_delta (c : ℕ) : HasSum (delta c) 1 := hasSum_ite_eq c (1 : ℝ)

/-- Every `i ∈ I(f)` has a stationary probability vector with leading index `i`, so the family
assumed in the tests below exists. -/
theorem exists_stationary : ∃ ρ : ℕ → ℕ → ℝ, ∀ i ∈ recordSet fit 1,
    IsStationaryProb fit 1 (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i := by
  classical
  refine ⟨fun i => if hi : i ∈ recordSet fit 1 then
    (existsUnique_isStationaryProb zero_le_one fit_pos fit_lim hi).exists.choose else 0,
    fun i hi => ?_⟩
  simp only [hi, ↓reduceDIte]
  exact (existsUnique_isStationaryProb zero_le_one fit_pos fit_lim hi).exists.choose_spec

/-- Started in class `1`, the orbit lies in the basin of `ρ²` (with `i⁻ = 0`): it converges to
`ρ²` coordinatewise and in `ℓ¹`. -/
example {ρ : ℕ → ℕ → ℝ} (hρ : ∀ i ∈ recordSet fit 1,
    IsStationaryProb fit 1 (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i) :
    (∀ k, Tendsto (fun n => orbit fit 1 (delta 1) n k) atTop (𝓝 (ρ 2 k))) ∧
      Tendsto (fun n => ∑' k, |orbit fit 1 (delta 1) n k - ρ 2 k|) atTop (𝓝 0) := by
  have hT := moran_infinite_basins (y := orbit fit 1 (delta 1)) one_pos fit_pos fit_max
    fit_lim hρ (delta_nonneg 1) (hasSum_delta 1) fun _ _ => rfl
  have h2 : 2 ∈ recordSet fit 1 := (mem_recordSet_fit 2).2 (Or.inr rfl)
  have hB : InBasin fit 1 (orbit fit 1 (delta 1) 0) 2 := by
    refine ⟨fun j hj hj2 k hk => ?_, 1, by norm_num, by norm_num [orbit, delta],
      fun j hj hj2 => ?_⟩
    · rcases (mem_recordSet_fit j).1 hj with rfl | rfl
      · simp [orbit, delta, show k = 0 by omega]
      · omega
    · rcases (mem_recordSet_fit j).1 hj with rfl | rfl <;> omega
  exact ⟨(hT.1 2 h2).1.2 hB, (hT.1 2 h2).2 hB⟩

/-- Started in class `0`, the orbit converges to `ρ⁰` and not to `ρ²`. -/
example {ρ : ℕ → ℕ → ℝ} (hρ : ∀ i ∈ recordSet fit 1,
    IsStationaryProb fit 1 (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i) :
    (∀ k, Tendsto (fun n => orbit fit 1 (delta 0) n k) atTop (𝓝 (ρ 0 k))) ∧
      ¬ ∀ k, Tendsto (fun n => orbit fit 1 (delta 0) n k) atTop (𝓝 (ρ 2 k)) := by
  have hT := moran_infinite_basins (y := orbit fit 1 (delta 0)) one_pos fit_pos fit_max
    fit_lim hρ (delta_nonneg 0) (hasSum_delta 0) fun _ _ => rfl
  have h0 : 0 ∈ recordSet fit 1 := (mem_recordSet_fit 0).2 (Or.inl rfl)
  have h2 : 2 ∈ recordSet fit 1 := (mem_recordSet_fit 2).2 (Or.inr rfl)
  refine ⟨(hT.1 0 h0).1.2 ⟨fun j _ hj => absurd hj (Nat.not_lt_zero j), 0, le_rfl,
    by norm_num [orbit, delta], fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩, fun h => ?_⟩
  have hB := (hT.1 2 h2).1.1 h
  have := hB.1 0 h0 (by norm_num) 0 le_rfl
  norm_num [orbit, delta] at this

/-- Started in class `3`, the orbit lies in no basin, and every coordinate tends to `0`. -/
example {ρ : ℕ → ℕ → ℝ} (hρ : ∀ i ∈ recordSet fit 1,
    IsStationaryProb fit 1 (ρ i) ∧ (∀ k < i, ρ i k = 0) ∧ 0 < ρ i i) (k : ℕ) :
    Tendsto (fun n => orbit fit 1 (delta 3) n k) atTop (𝓝 0) := by
  have hT := moran_infinite_basins (y := orbit fit 1 (delta 3)) one_pos fit_pos fit_max
    fit_lim hρ (delta_nonneg 3) (hasSum_delta 3) fun _ _ => rfl
  refine hT.2 (fun i hi => ?_) (fun i hi hB => ?_) k
  · rcases fit_strict hi with rfl | rfl
    · exact (one_lt_mul_exp (by norm_num [fit])).ne'
    · exact (one_lt_mul_exp (by norm_num [fit])).ne'
  · obtain ⟨m, hm, hpos, -⟩ := hB.2
    have hi2 : i ≤ 2 := by rcases (mem_recordSet_fit i).1 hi with rfl | rfl <;> omega
    have hm3 : m ≠ 3 := by omega
    simp [orbit, delta, hm3] at hpos

end DomainsTest.Biology.Dynamics.QuasispeciesLongGenomeMoranInfiniteBasins
