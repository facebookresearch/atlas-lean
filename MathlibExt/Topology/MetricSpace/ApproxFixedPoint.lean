/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed points from concentrating approximate fixed points

Let `φ` be a continuous self-map of a complete metric space and `H` a closed set. If `H` contains
points `p` with `dist (φ p) p` arbitrarily small, and such approximate fixed points concentrate
(for every `δ > 0` there is `ε > 0` such that any two points of `H` moved by less than `ε` are
within `δ` of each other), then `φ` has a fixed point in `H`.

A sequence of `1 / (n + 1)`-approximate fixed points is Cauchy by the concentration hypothesis; its
limit lies in `H` and is fixed by continuity.

## Main results

* `Function.exists_mem_isFixedPt_of_approx`: the fixed point exists.
-/

@[expose] public section

open Metric Filter Topology

namespace Function

/-- A continuous self-map `φ` of a complete metric space has a fixed point in the closed set `H` if
`H` contains `ε`-approximate fixed points for every `ε > 0` and approximate fixed points in `H`
concentrate: for each `δ > 0` some `ε > 0` makes any two `ε`-approximate fixed points in `H` lie
within `δ` of each other. -/
theorem exists_mem_isFixedPt_of_approx {E : Type*} [MetricSpace E] [CompleteSpace E]
    {H : Set E} (hH : IsClosed H) (φ : E → E) (hφ : Continuous φ)
    (h_inf : ∀ ε > 0, ∃ p ∈ H, dist (φ p) p < ε)
    (h_conc : ∀ δ > 0, ∃ ε > 0, ∀ p ∈ H, ∀ q ∈ H,
        dist (φ p) p < ε → dist (φ q) q < ε → dist p q ≤ δ) :
    ∃ r ∈ H, IsFixedPt φ r := by
  have hseq : ∀ n : ℕ, ∃ p ∈ H, dist (φ p) p < 1 / ((n : ℝ) + 1) :=
    fun n => h_inf _ (by positivity)
  choose a ha_mem ha_dist using hseq
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := h_conc (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNge : (0 : ℝ) < (N : ℝ) := by linarith [div_pos one_pos hδpos]
    have hNδ : 1 / ((N : ℝ) + 1) < δ := by
      have h1 : 1 / ((N : ℝ) + 1) < 1 / (N : ℝ) :=
        div_lt_div_of_pos_left one_pos hNge (by linarith)
      have h2 : 1 / (N : ℝ) < δ := by
        rw [div_lt_iff₀ hNge]
        have := (div_lt_iff₀ hδpos).mp hN
        linarith
      linarith
    have hmN : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hnN : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hm_lt : dist (φ (a m)) (a m) < δ :=
      calc dist (φ (a m)) (a m) < 1 / ((m : ℝ) + 1) := ha_dist m
        _ ≤ 1 / ((N : ℝ) + 1) := by
          apply div_le_div_of_nonneg_left (by linarith : (0:ℝ) ≤ 1) hNpos hmN
        _ < δ := hNδ
    have hn_lt : dist (φ (a n)) (a n) < δ :=
      calc dist (φ (a n)) (a n) < 1 / ((n : ℝ) + 1) := ha_dist n
        _ ≤ 1 / ((N : ℝ) + 1) := by
          apply div_le_div_of_nonneg_left (by linarith : (0:ℝ) ≤ 1) hNpos hnN
        _ < δ := hNδ
    linarith [hδ _ (ha_mem m) _ (ha_mem n) hm_lt hn_lt]
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨r, ?_, ?_⟩
  · exact hH.mem_of_tendsto hr (Filter.Eventually.of_forall ha_mem)
  · have hfr : Tendsto (fun n => φ (a n)) atTop (nhds (φ r)) :=
      (hφ.tendsto _).comp hr
    have hdist_zero : Tendsto (fun n => dist (φ (a n)) (a n)) atTop (nhds 0) := by
      apply squeeze_zero (fun n => dist_nonneg) (fun n => le_of_lt (ha_dist n))
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have key : dist (φ r) r = 0 := by
      have h1 : Tendsto (fun n => dist (φ (a n)) (a n)) atTop
          (nhds (dist (φ r) r)) :=
        hfr.dist hr
      exact tendsto_nhds_unique h1 hdist_zero
    exact dist_eq_zero.mp key

end Function
