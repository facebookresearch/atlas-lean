/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionPathMeasurable
public import Mathlib.Topology.Instances.Discrete
import Mathlib.Tactic.Linarith

/-! # Finite grid samples of càdlàg paths -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted
namespace ReactionGrid

private lemma size_pos (n : ℕ) : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity

-- The grid ends at n + 1 and has spacing 1 / (n + 1).
@[nolint docBlame] def cap (n : ℕ) := (n + 1) * (n + 1)

@[nolint docBlame] noncomputable def index (n : ℕ) (t : ℝ≥0) : Fin (cap n + 1) :=
  ⟨min ⌊t * ((n : ℝ≥0) + 1)⌋₊ (cap n), Nat.lt_succ_of_le (min_le_right ..)⟩

@[nolint docBlame] noncomputable def grid (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((n : ℝ≥0) + 1)

@[nolint docBlame] noncomputable def sample (n : ℕ) (t : ℝ≥0) : ℝ≥0 := grid n (index n t).val

@[nolint docBlame] noncomputable def knot (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  grid n ⌈t * ((n : ℝ≥0) + 1)⌉₊

lemma sample_le (n : ℕ) (t : ℝ≥0) : sample n t ≤ t := by
  apply (div_le_iff₀ (size_pos n)).mpr
  exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le zero_le)

private lemma index_eq_floor (n : ℕ) {t : ℝ≥0} (ht : t ≤ (n : ℝ≥0) + 1) :
    (index n t).val = ⌊t * ((n : ℝ≥0) + 1)⌋₊ := by
  apply min_eq_left
  have h : t * ((n : ℝ≥0) + 1) ≤ (cap n : ℝ≥0) := by
    simpa only [cap, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      mul_le_mul_of_nonneg_right ht zero_le
  simpa only [Nat.floor_natCast] using Nat.floor_mono h

lemma lt_sample_add_mesh (n : ℕ) {t : ℝ≥0} (ht : t ≤ (n : ℝ≥0) + 1) :
    t < sample n t + 1 / ((n : ℝ≥0) + 1) := by
  rw [sample, index_eq_floor n ht, grid, ← add_div, lt_div_iff₀ (size_pos n)]
  exact Nat.lt_floor_add_one _

lemma le_knot (n : ℕ) (t : ℝ≥0) : t ≤ knot n t := by
  exact (le_div_iff₀ (size_pos n)).mpr (Nat.le_ceil _)

lemma knot_lt_add_mesh (n : ℕ) (t : ℝ≥0) : knot n t < t + 1 / ((n : ℝ≥0) + 1) := by
  rw [knot, grid, div_lt_iff₀ (size_pos n), add_mul, div_mul_cancel₀ _ (size_pos n).ne']
  exact Nat.ceil_lt_add_one zero_le

lemma le_sample_iff_knot_le (n : ℕ) (u : ℝ≥0) {t : ℝ≥0} (ht : t ≤ (n : ℝ≥0) + 1) :
    u ≤ sample n t ↔ knot n u ≤ t := by
  rw [sample, index_eq_floor n ht, grid, le_div_iff₀ (size_pos n), ← Nat.ceil_le,
    knot, grid, div_le_iff₀ (size_pos n), Nat.le_floor_iff zero_le]

private lemma indexNat_rightContinuous (n : ℕ) :
    IsRightContinuous (fun t ↦ (index n t).val) := by
  intro t
  let v := t * ((n : ℝ≥0) + 1)
  let b := ((⌊v⌋₊ + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)
  have htb : t < b := (lt_div_iff₀ (size_pos n)).mpr (by
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one v)
  refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ ↦ (index n t).val) ?_ rfl
  have hE : ∀ᶠ u in 𝓝[>] t, u < b := mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds htb)
  filter_upwards [hE, self_mem_nhdsWithin] with u hub htu
  have hlt : u * ((n : ℝ≥0) + 1) < (⌊v⌋₊ + 1 : ℕ) := (lt_div_iff₀ (size_pos n)).mp hub
  have hl : ⌊v⌋₊ ≤ ⌊u * ((n : ℝ≥0) + 1)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt htu) zero_le)
  have hu : ⌊u * ((n : ℝ≥0) + 1)⌋₊ < ⌊v⌋₊ + 1 := (Nat.floor_lt zero_le).mpr hlt
  have he : ⌊u * ((n : ℝ≥0) + 1)⌋₊ = ⌊v⌋₊ := le_antisymm (Nat.le_of_lt_succ hu) hl
  change min ⌊u * ((n : ℝ≥0) + 1)⌋₊ (cap n) = min ⌊v⌋₊ (cap n)
  rw [he]

private lemma indexNat_cadlag (n : ℕ) : IsCadlag (fun t ↦ (index n t).val) := by
  have hmono : Monotone (fun t ↦ (index n t).val) := by
    intro t u h
    exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_right h zero_le))
  exact ⟨indexNat_rightContinuous n, fun t ↦ ⟨_, hmono.tendsto_nhdsLT t⟩⟩

-- Reconstruct a right-continuous piecewise-constant path from finitely many samples.
@[nolint docBlame] noncomputable def fromSamples {d : ℕ} (n : ℕ)
    (v : Fin (cap n + 1) → Fin d → ℝ) : ReactionPath d where
  toFun t := v (index n t)
  cadlag := by
    let value (j : ℕ) := if h : j < cap n + 1 then v ⟨j, h⟩ else 0
    have hc : Continuous value := continuous_of_discreteTopology
    have he : (fun t ↦ value (index n t).val) = fun t ↦ v (index n t) := by
      funext t
      exact dite_eq_left (index n t).isLt
    exact he ▸ (indexNat_cadlag n).continuous_comp hc

lemma continuous_fromSamples {d : ℕ} (n : ℕ) :
    Continuous (fromSamples (d := d) n) := by
  apply SeqContinuous.continuous
  intro v w h
  apply J1Converges.tendsto
  intro T _ _ ε hε
  have he := (Metric.tendsto_nhds.mp h) ε hε
  filter_upwards [he] with k hk
  refine ⟨OrderIso.refl _, fun _ ↦ ?_, fun t ↦ ?_⟩
  · simpa only [OrderIso.refl_apply, sub_self, abs_zero] using hε
  · exact (dist_pi_lt_iff hε).mp hk (index n t)

@[nolint docBlame] noncomputable def approximation {d : ℕ} (n : ℕ) (x : ReactionPath d) :
    ReactionPath d := fromSamples n (fun j ↦ x (grid n j.val))

lemma approximation_apply {d : ℕ} (n : ℕ) (x : ReactionPath d) (t : ℝ≥0) :
    approximation n x t = x (sample n t) := rfl

lemma measurable_approximation {d : ℕ} (n : ℕ) :
    Measurable (approximation (d := d) n) :=
  (continuous_fromSamples n).measurable.comp
    (Measurable.of_eval fun _ ↦ measurable_reactionPath_eval _)

end ReactionGrid
end ProbabilityTheory.ReactionTimeChange
