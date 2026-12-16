/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Exact penalties without nearest feasible points

Approximate repair suffices to transfer lower bounds for nonexpansive objectives. Testing
the transfer on distance functions gives the converse. A multiplier above one also controls
the violation and the objective value of a feasible repair of a near minimizer.
-/

public section

open Set

namespace MathlibExt.Analysis.Variational

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {R f : X → ℝ}

/-- In a pseudometric space, every point can be moved into `s` within its budget `R` plus
arbitrarily small positive slack if and only if, for every real 1-Lipschitz objective `f`,
every lower bound for `f` on `s` is a global lower bound for `f + R`. -/
theorem approx_repair_iff_penalty_lower_bounds :
    (∀ x : X, ∀ δ : ℝ, 0 < δ → ∃ y ∈ s, dist y x < R x + δ) ↔
      ∀ f : X → ℝ, LipschitzWith 1 f → ∀ b : ℝ, (∀ y ∈ s, b ≤ f y) →
        ∀ x, b ≤ f x + R x := by
  constructor
  · intro repair f hf b hb x
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨y, hy, hd⟩ := repair x δ hδ
    have h : |f y - f x| ≤ dist y x := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y x
    linarith [(abs_le.mp h).2, hb y hy]
  · intro transfer x δ hδ
    by_contra h
    have hb (y : X) (hy : y ∈ s) : R x + δ ≤ dist y x :=
      le_of_not_gt fun hlt => h ⟨y, hy, hlt⟩
    have hle := transfer _ (LipschitzWith.dist_left x) _ hb x
    rw [dist_self, zero_add] at hle
    exact (lt_add_of_pos_right (R x) hδ).not_ge hle

/-- Suppose `R` vanishes on `s` and bounds the cost of repair up to any positive slack.
For a real 1-Lipschitz objective `f` and multiplier `p > 1`, an `ε`-approximate global
minimizer `x` of `f + p * R` satisfies `R x ≤ ε / (p - 1)`. At every slack `δ > 0`, one
feasible point lies within `R x + δ` of `x` and has objective value at most
`ε + δ - (p - 1) * R x` above every feasible comparison value. -/
theorem repair_of_approx_penalized_min
    (repair : ∀ x : X, ∀ δ : ℝ, 0 < δ → ∃ y ∈ s, dist y x < R x + δ)
    (hzero : ∀ y ∈ s, R y = 0) (hf : LipschitzWith 1 f) {p ε : ℝ} (hp : 1 < p)
    {x : X} (hx : ∀ y, f x + p * R x ≤ f y + p * R y + ε) :
    R x ≤ ε / (p - 1) ∧ ∀ δ : ℝ, 0 < δ → ∃ y ∈ s, dist y x < R x + δ ∧
      ∀ z ∈ s, f y + (p - 1) * R x ≤ f z + ε + δ := by
  have hb (z : X) (hz : z ∈ s) : f x + p * R x - ε ≤ f z := by
    have h := hx z
    rw [hzero z hz, mul_zero, add_zero] at h
    exact sub_le_iff_le_add.mpr h
  constructor
  · apply (le_div_iff₀ (sub_pos.mpr hp)).mpr
    linarith [approx_repair_iff_penalty_lower_bounds.mp repair f hf _ hb x]
  · intro δ hδ
    obtain ⟨y, hy, hd⟩ := repair x δ hδ
    refine ⟨y, hy, hd, fun z hz => ?_⟩
    have h : |f y - f x| ≤ dist y x := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul y x
    linarith [(abs_le.mp h).2, hb z hz]

/-- If a nonnegative repair budget vanishes exactly on the feasible set and allows repair
with every positive slack, the global minimizers of a real 1-Lipschitz objective penalized
by `p` times the budget, for `p > 1`, are exactly its feasible constrained minimizers. -/
theorem isMinOn_penalized_iff_feasible_min
    (repair : ∀ x : X, ∀ δ : ℝ, 0 < δ → ∃ y ∈ s, dist y x < R x + δ)
    (hn : ∀ x, 0 ≤ R x) (hz : ∀ x, R x = 0 ↔ x ∈ s) (hf : LipschitzWith 1 f)
    {p : ℝ} (hp : 1 < p) (x : X) :
    IsMinOn (fun y => f y + p * R y) univ x ↔ x ∈ s ∧ IsMinOn f s x := by
  constructor
  · intro h
    have hmin (y : X) : f x + p * R x ≤ f y + p * R y + 0 := by
      rw [add_zero]
      exact isMinOn_iff.mp h y (mem_univ y)
    have hle := (repair_of_approx_penalized_min repair (fun y => (hz y).mpr) hf hp hmin).1
    rw [zero_div] at hle
    have hx := le_antisymm hle (hn x)
    refine ⟨(hz x).mp hx, isMinOn_iff.mpr fun y hy => ?_⟩
    simpa only [hx, (hz y).mpr hy, mul_zero, add_zero] using hmin y
  · rintro ⟨hx, h⟩
    refine isMinOn_iff.mpr fun y _ => ?_
    change f x + p * R x ≤ f y + p * R y
    rw [(hz x).mpr hx, mul_zero, add_zero]
    have hle := approx_repair_iff_penalty_lower_bounds.mp repair f hf (f x) (isMinOn_iff.mp h) y
    exact hle.trans (add_le_add_right (le_mul_of_one_le_left (hn y) hp.le) _)

end MathlibExt.Analysis.Variational
