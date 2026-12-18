/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.QuasispeciesLongGenomeEigenInfiniteBasins
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tests for `Domains.Biology.Dynamics.QuasispeciesLongGenomeEigenInfiniteBasins`.

The fitness landscape `f(0) = 9`, `f(1) = 8`, `f(k) = 1` for `k ≥ 2`, with `a = 1`, satisfies all
hypotheses of `eigen_infinite_basins`, including the extra condition of its last clause, and has
the two-element index set `I(f) = {0, 1}`; the stationary vectors `ρ⁰`, `ρ¹` are taken from
`existsUnique_isStationaryProb`. For every solution started at a probability vector:

* **basin of `0`** (`i⁻ = -1`): `y(0)₀ > 0` gives convergence to `ρ⁰`, coordinatewise and in `ℓ¹`;
* **basin of `1`** (`i⁻ = 0`): `y(0)₀ = 0 < y(0)₁` gives convergence to `ρ¹`, in `ℓ¹`, and rules
  out convergence to `ρ⁰`;
* **converse direction**: convergence to `ρ¹` forces `y(0)₀ = 0 < y(0)₁`;
* **outside every basin**: `y(0)₀ = y(0)₁ = 0` gives `yₖ(t) → 0` for every `k`. -/

namespace DomainsTest.Biology.Dynamics.QuasispeciesLongGenomeEigenInfiniteBasins

open Domains.Biology.Dynamics.QuasispeciesLongGenome
open WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted
open Filter Topology
open scoped lp

/-- Two-record fitness landscape: `f(0) = 9`, `f(1) = 8` and `f(k) = 1` for `k ≥ 2`. -/
noncomputable def fit : ℕ → ℝ
  | 0 => 9
  | 1 => 8
  | _ + 2 => 1

theorem fit_of_two_le {k : ℕ} (hk : 2 ≤ k) : fit k = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

theorem fit_pos (k : ℕ) : 0 < fit k := by
  rcases k with _ | _ | k <;> norm_num [fit]

theorem fit_lt_fit_zero (k : ℕ) (hk : 0 < k) : fit k < fit 0 := by
  rcases k with _ | _ | k
  · omega
  · norm_num [fit]
  · norm_num [fit]

theorem tendsto_fit : Tendsto fit atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨2, fun _ hk => (fit_of_two_le hk).symm⟩)

theorem exp_neg_one_bounds : 1 / 3 < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 := by
  have h1 := Real.exp_one_gt_two
  have h2 := Real.exp_one_lt_three
  have h3 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (-1)
  constructor <;> nlinarith

/-- The index set of the landscape is `I(f) = {0, 1}`. -/
theorem recordSet_fit : recordSet fit 1 = {0, 1} := by
  obtain ⟨h1, h2⟩ := exp_neg_one_bounds
  ext i
  constructor
  · rintro ⟨hi, -⟩
    rcases i with _ | _ | i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [fit_of_two_le (by omega)] at hi
      linarith
  · rintro (h | h) <;> rw [h]
    · refine ⟨?_, fun j hj => fit_lt_fit_zero j hj⟩
      change 1 < 9 * Real.exp (-1)
      linarith
    · refine ⟨?_, fun j hj => ?_⟩
      · change 1 < 8 * Real.exp (-1)
        linarith
      · rw [fit_of_two_le (by omega)]
        norm_num [fit]

/-- The strict records from the right are `0` and `1`, and `f(i) e^{-1} ≠ 1` for both. -/
theorem fit_record_ne :
    ∀ i, (∀ j, i < j → fit j < fit i) → fit i * Real.exp (-1) ≠ 1 := by
  intro i hrec
  obtain ⟨h1, -⟩ := exp_neg_one_bounds
  rcases i with _ | _ | i
  · change 9 * Real.exp (-1) ≠ 1
    exact ne_of_gt (by linarith)
  · change 8 * Real.exp (-1) ≠ 1
    exact ne_of_gt (by linarith)
  · have := hrec (i + 3) (by omega)
    rw [fit_of_two_le (by omega), fit_of_two_le (by omega)] at this
    exact absurd this (lt_irrefl _)

theorem exists_rho (i : ℕ) : ∃ ρ : ℕ → ℝ, i ∈ recordSet fit 1 →
    IsStationaryProb fit 1 ρ ∧ (∀ k < i, ρ k = 0) ∧ 0 < ρ i := by
  by_cases hi : i ∈ recordSet fit 1
  · obtain ⟨ρ, hρ, -⟩ := existsUnique_isStationaryProb zero_le_one fit_pos tendsto_fit hi
    exact ⟨ρ, fun _ => hρ⟩
  · exact ⟨0, fun h => absurd h hi⟩

/-- The stationary probability vector `ρⁱ` with leading index `i ∈ I(f)`. -/
noncomputable def rho (i : ℕ) : ℕ → ℝ := Classical.choose (exists_rho i)

theorem rho_spec : ∀ i ∈ recordSet fit 1,
    IsStationaryProb fit 1 (rho i) ∧ (∀ k < i, rho i k = 0) ∧ 0 < rho i i :=
  fun i hi => Classical.choose_spec (exists_rho i) hi

theorem mem_recordSet_zero : 0 ∈ recordSet fit 1 := by
  rw [recordSet_fit]
  exact Or.inl rfl

theorem mem_recordSet_one : 1 ∈ recordSet fit 1 := by
  rw [recordSet_fit]
  exact Or.inr rfl

/-- The basin condition of `0` is `y₀ 0 > 0`. -/
theorem inBasin_zero_iff (y₀ : ℕ → ℝ) : InBasin fit 1 y₀ 0 ↔ 0 < y₀ 0 := by
  constructor
  · rintro ⟨-, m, hm, hpos, -⟩
    rwa [Nat.le_zero.1 hm] at hpos
  · intro h
    exact ⟨fun j _ hj => absurd hj (Nat.not_lt_zero j), 0, le_rfl, h,
      fun j _ hj => absurd hj (Nat.not_lt_zero j)⟩

/-- The basin condition of `1` is `y₀ 0 = 0 < y₀ 1` (here `i⁻ = 0`). -/
theorem inBasin_one_iff (y₀ : ℕ → ℝ) : InBasin fit 1 y₀ 1 ↔ y₀ 0 = 0 ∧ 0 < y₀ 1 := by
  constructor
  · rintro ⟨h1, m, hm, hpos, h2⟩
    have hm1 : m = 1 := by
      have := h2 0 mem_recordSet_zero one_pos
      omega
    exact ⟨h1 0 mem_recordSet_zero one_pos 0 le_rfl, hm1 ▸ hpos⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun j _ hj k hk => ?_, 1, le_rfl, h1, fun j _ hj => hj⟩
    rw [show k = 0 by omega]
    exact h0

section Solutions

variable {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution fit 1 y) (hy0 : ∀ k, 0 ≤ y 0 k)
  (hy1 : ∑' k, y 0 k = 1)

include hy hy0 hy1

/-- Basin of `0`: a positive master-sequence frequency gives convergence to `ρ⁰`, coordinatewise
and in `ℓ¹`. -/
theorem tendsto_rho_zero (h0 : 0 < y 0 0) :
    (∀ k, Tendsto (fun t => y t k) atTop (𝓝 (rho 0 k))) ∧
      Tendsto (fun t => ∑' k, |y t k - rho 0 k|) atTop (𝓝 0) := by
  have h := (eigen_infinite_basins one_pos fit_pos fit_lt_fit_zero tendsto_fit rho_spec hy hy0
    hy1).1 0 mem_recordSet_zero
  have hb := (inBasin_zero_iff (y 0)).2 h0
  exact ⟨h.1.2 hb, h.2 hb⟩

/-- Basin of `1`: `y(0)₀ = 0 < y(0)₁` gives convergence to `ρ¹` in `ℓ¹` and excludes
convergence to `ρ⁰`. -/
theorem tendsto_rho_one (h0 : y 0 0 = 0) (h1 : 0 < y 0 1) :
    (∀ k, Tendsto (fun t => y t k) atTop (𝓝 (rho 1 k))) ∧
      Tendsto (fun t => ∑' k, |y t k - rho 1 k|) atTop (𝓝 0) ∧
      ¬ ∀ k, Tendsto (fun t => y t k) atTop (𝓝 (rho 0 k)) := by
  have H := (eigen_infinite_basins one_pos fit_pos fit_lt_fit_zero tendsto_fit rho_spec hy hy0
    hy1).1
  have hb := (inBasin_one_iff (y 0)).2 ⟨h0, h1⟩
  refine ⟨(H 1 mem_recordSet_one).1.2 hb, (H 1 mem_recordSet_one).2 hb, fun hconv => ?_⟩
  have := (inBasin_zero_iff (y 0)).1 ((H 0 mem_recordSet_zero).1.1 hconv)
  rw [h0] at this
  exact lt_irrefl _ this

/-- Converse direction: convergence to `ρ¹` forces `y(0)₀ = 0 < y(0)₁`. -/
theorem basin_of_tendsto_rho_one (hconv : ∀ k, Tendsto (fun t => y t k) atTop (𝓝 (rho 1 k))) :
    y 0 0 = 0 ∧ 0 < y 0 1 :=
  (inBasin_one_iff (y 0)).1 (((eigen_infinite_basins one_pos fit_pos fit_lt_fit_zero tendsto_fit
    rho_spec hy hy0 hy1).1 1 mem_recordSet_one).1.1 hconv)

/-- Outside every basin: `y(0)₀ = y(0)₁ = 0` gives `yₖ(t) → 0` for every `k`. -/
theorem tendsto_zero_outside (h0 : y 0 0 = 0) (h1 : y 0 1 = 0) (k : ℕ) :
    Tendsto (fun t => y t k) atTop (𝓝 0) := by
  refine (eigen_infinite_basins one_pos fit_pos fit_lt_fit_zero tendsto_fit rho_spec hy hy0
    hy1).2 fit_record_ne (fun i hi hb => ?_) k
  rw [recordSet_fit] at hi
  rcases hi with rfl | rfl
  · have := (inBasin_zero_iff (y 0)).1 hb
    rw [h0] at this
    exact lt_irrefl _ this
  · have := ((inBasin_one_iff (y 0)).1 hb).2
    rw [h1] at this
    exact lt_irrefl _ this

end Solutions

end DomainsTest.Biology.Dynamics.QuasispeciesLongGenomeEigenInfiniteBasins
