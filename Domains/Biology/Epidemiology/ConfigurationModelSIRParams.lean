/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRSelect

/-!
# Choosing the parameters

Given `ε > 0`, a degree law `p` and `h_I(θ) < 0` on `(0, 1)`, there are `θ ∈ (0, 1)`, a
truncation `K` and `δ > 0`, all independent of the size `n`, with

* `α_S - α_S ∑_{k ≤ K} p_k θ^k + (K + 1) δ < ε`, and
* `h_I(θ) + α_S ∑_{k > K} k p_k θ^k + δ (∑_{k ≤ K} k + 2) < 0`

(`exists_params`). The limit in `n` is taken only after this choice.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset Filter Topology

/-- **Choice of the parameters.** Let `αS > 0`, let `p : ℕ → ℝ` be nonnegative with
`∑_k p_k = 1` and `∑_k k p_k` summable, let `F : ℝ → ℝ` satisfy `F(θ) < 0` for every
`θ ∈ (0, 1)`, and let `ε > 0`. Then there are `θ ∈ (0, 1)`, `K ∈ ℕ` and `δ > 0` such that
`αS - αS ∑_{k ≤ K} p_k θ^k + (K + 1) δ < ε` and
`F(θ) + αS (∑_k k p_k θ^k - ∑_{k ≤ K} k p_k θ^k) + δ (∑_{k ≤ K} k + 2) < 0`.

Source: derived here. -/
theorem exists_params {p : ℕ → ℝ} {αS : ℝ} (hαS : 0 < αS) (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1) (hmean : Summable fun k : ℕ => (k : ℝ) * p k) (F : ℝ → ℝ)
    (hF : ∀ θ, 0 < θ → θ < 1 → F θ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧
      αS - αS * ∑ k ∈ range (K + 1), p k * θ ^ k + (K + 1) * δ < ε ∧
      F θ + αS * (∑' k : ℕ, (k : ℝ) * p k * θ ^ k -
        ∑ k ∈ range (K + 1), (k : ℝ) * p k * θ ^ k) +
        δ * (∑ k ∈ range (K + 1), (k : ℝ) + 2) < 0 := by
  -- `K₀` with `∑_{k ≤ K₀} p_k ≥ 1 - ε / (4 α_S)`
  set e : ℝ := ε / (4 * αS) with he
  have he0 : 0 < e := by positivity
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hsum.tendsto_sum_nat) e he0
  have hK₀' : 1 - e ≤ ∑ k ∈ range (K₀ + 1), p k := by
    have := hK₀ (K₀ + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at this; linarith
  -- `θ` with `θ^{K₀} ≥ 1 - e`
  set t : ℝ := min (1 / 2) (e / (K₀ + 1)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  set θ : ℝ := 1 - t
  have hθ0 : 0 < θ := by simp only [θ]; linarith
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  have hθK : 1 - e ≤ θ ^ (K₀ + 1) := by
    have hb := one_add_mul_le_pow (a := -t) (by linarith) (K₀ + 1)
    have hte : (K₀ + 1 : ℝ) * t ≤ e := by
      have : t ≤ e / (K₀ + 1) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity), mul_comm] at this
    simp only [θ]
    rw [show (1 : ℝ) - t = 1 + -t by ring]
    push_cast at hb
    nlinarith
  have hFθ := hF θ hθ0 hθ1
  -- `K ≥ K₀` with a small tail
  have hsumθ : Summable fun k : ℕ => (k : ℝ) * p k * θ ^ k :=
    hmean.of_nonneg_of_le (fun k => by have := hp k; positivity)
      (fun k => by
        have h1 : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
        have h2 : 0 ≤ (k : ℝ) * p k := by have := hp k; positivity
        nlinarith)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hsumθ.hasSum.tendsto_sum_nat)
    (-F θ / (2 * αS)) (div_pos (by linarith) (by positivity))
  set K := max K₀ K₁
  have htail : αS * (∑' k : ℕ, (k : ℝ) * p k * θ ^ k -
      ∑ k ∈ range (K + 1), (k : ℝ) * p k * θ ^ k) < -F θ / 2 := by
    have := hK₁ (K + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at this
    have h1 : ∑' k : ℕ, (k : ℝ) * p k * θ ^ k - ∑ k ∈ range (K + 1), (k : ℝ) * p k * θ ^ k <
        -F θ / (2 * αS) := by linarith
    calc αS * (∑' k : ℕ, (k : ℝ) * p k * θ ^ k - ∑ k ∈ range (K + 1), (k : ℝ) * p k * θ ^ k)
        < αS * (-F θ / (2 * αS)) := mul_lt_mul_of_pos_left h1 hαS
      _ = -F θ / 2 := by field_simp
  -- the truncated mass
  have hmass : αS - αS * ∑ k ∈ range (K + 1), p k * θ ^ k ≤ ε / 2 := by
    have h1 : ∑ k ∈ range (K₀ + 1), p k * θ ^ (K₀ + 1) ≤
        ∑ k ∈ range (K + 1), p k * θ ^ k := by
      calc ∑ k ∈ range (K₀ + 1), p k * θ ^ (K₀ + 1)
          ≤ ∑ k ∈ range (K₀ + 1), p k * θ ^ k :=
            sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hθ0.le hθ1.le
                (show k ≤ K₀ + 1 by have := mem_range.mp hk; omega)) (hp k)
        _ ≤ ∑ k ∈ range (K + 1), p k * θ ^ k :=
            sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (le_max_left K₀ K₁)))
              fun k _ _ => mul_nonneg (hp k) (pow_nonneg hθ0.le k)
    rw [← sum_mul] at h1
    have hpos : 0 ≤ ∑ k ∈ range (K + 1), p k * θ ^ k :=
      sum_nonneg fun k _ => mul_nonneg (hp k) (pow_nonneg hθ0.le k)
    by_cases he2 : 1 / 2 < e
    · have : αS ≤ ε / 2 := by
        simp only [e] at he2; rw [lt_div_iff₀ (by positivity)] at he2; linarith
      nlinarith
    push Not at he2
    have h2 : (1 - e) * (1 - e) ≤ (∑ k ∈ range (K₀ + 1), p k) * θ ^ (K₀ + 1) :=
      mul_le_mul hK₀' hθK (by linarith) (sum_nonneg fun k _ => hp k)
    have h3 : αS * (1 - 2 * e) ≤ αS * ∑ k ∈ range (K + 1), p k * θ ^ k := by
      have : 1 - 2 * e ≤ ∑ k ∈ range (K + 1), p k * θ ^ k := by nlinarith
      exact mul_le_mul_of_nonneg_left this hαS.le
    have : αS * (2 * e) = ε / 2 := by simp only [e]; field_simp; ring
    linarith
  -- `δ`
  have hS : 0 < ∑ k ∈ range (K + 1), (k : ℝ) + 2 := by
    have : 0 ≤ ∑ k ∈ range (K + 1), (k : ℝ) := sum_nonneg fun k _ => Nat.cast_nonneg _
    linarith
  set δ : ℝ := min (ε / (4 * (K + 1))) (-F θ / (4 * (∑ k ∈ range (K + 1), (k : ℝ) + 2)))
  have hδ0 : 0 < δ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  refine ⟨θ, hθ0, hθ1, K, δ, hδ0, ?_, ?_⟩
  · have : (K + 1 : ℝ) * δ ≤ ε / 4 := by
      have h := min_le_left (ε / (4 * (K + 1)))
        (-F θ / (4 * (∑ k ∈ range (K + 1), (k : ℝ) + 2)))
      calc (K + 1 : ℝ) * δ ≤ (K + 1) * (ε / (4 * (K + 1))) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = ε / 4 := by field_simp
    linarith
  · have : δ * (∑ k ∈ range (K + 1), (k : ℝ) + 2) ≤ -F θ / 4 := by
      have h := min_le_right (ε / (4 * (K + 1)))
        (-F θ / (4 * (∑ k ∈ range (K + 1), (k : ℝ) + 2)))
      calc δ * (∑ k ∈ range (K + 1), (k : ℝ) + 2)
          ≤ -F θ / (4 * (∑ k ∈ range (K + 1), (k : ℝ) + 2)) *
              (∑ k ∈ range (K + 1), (k : ℝ) + 2) := mul_le_mul_of_nonneg_right h hS.le
        _ = -F θ / 4 := by field_simp
    linarith

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
