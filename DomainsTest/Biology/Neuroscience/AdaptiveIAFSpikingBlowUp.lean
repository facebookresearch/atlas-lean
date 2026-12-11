/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.AdaptiveIAFSpikingBlowUp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of the strict spiking zone and of the time interval of the current bound -/

open AdaptiveIAF Set Filter Topology
open scoped ContDiff

@[expose] public section

-- The upper equilibrium is excluded, even when the initial state lies on the adaptation nullcline.
example : ¬ InSpikingZone (fun x ↦ x ^ 2) 1 0 1 1 := by
  intro h
  have := h.2 1 le_rfl
  norm_num at this

-- With zero coupling and adaptation rate the Euler voltage increases but the adaptation is flat.
example : StrictMono (fun n : ℕ ↦ (n : ℝ)) ∧ Monotone (fun _ : ℕ ↦ (0 : ℝ)) := by
  have hz : InSpikingZone (fun _ ↦ 1) 0 0 (0 : ℕ) 0 := by
    constructor
    · simp
    · intro x _; simp
  have h := euler_spikingZone (F := fun _ ↦ 1) (i := fun _ ↦ 0) (v := fun n ↦ (n : ℝ))
    (w := fun _ ↦ 0) (a := 0) (h := 1) continuous_const le_rfl le_rfl zero_lt_one (by norm_num)
    (fun _ ↦ le_rfl) hz (fun n ↦ by simp) (fun _ ↦ by simp)
  exact ⟨h.2.1, h.2.2.1⟩

-- At the quadratic spike from (2,2), both state coordinates diverge at the same finite time.
example : ∃ B > (0 : ℝ), ∃ v w : ℝ → ℝ, v 0 = 2 ∧ w 0 = 2 ∧
    (∀ t ∈ Ico 0 B, HasDerivAt v (v t ^ 2 - w t) t ∧ HasDerivAt w (v t - w t) t) ∧
    Tendsto v (𝓝[<] B) atTop ∧ Tendsto w (𝓝[<] B) atTop := by
  have hz : InSpikingZone (fun x ↦ x ^ 2) 1 0 2 2 := by
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    nlinarith [sq_nonneg (x - 2)]
  have h := exists_finite_spike (F := fun x ↦ x ^ 2) (I := fun _ ↦ 0) (s := 0) (a := 1)
    (by fun_prop) continuous_const zero_le_one zero_le_one (fun _ _ ↦ le_rfl) hz
    (α := 1) (p := 2) zero_lt_one (by norm_num) (by simp)
  obtain ⟨B, hB, v, w, hv0, hw0, hd, hl⟩ := h
  have hz' : InSpikingZone (fun x ↦ x ^ 2) 1 0 (v 0) (w 0) := by rwa [hv0, hw0]
  have hw := quadratic_adaptation_tendsto_at_spike (I := fun _ ↦ 0) (J := 0) hB
    zero_lt_one zero_lt_one hz' (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (hd t ht).1) (fun t ht ↦ (hd t ht).2) hl
  exact ⟨B, hB, v, w, hv0, hw0, by simpa only [add_zero, one_mul] using hd, hl, hw⟩

-- Switching the nonlinearity to the fourth power keeps the explosion but makes adaptation finite.
example : ∃ B > (0 : ℝ), ∃ v w : ℝ → ℝ, v 0 = 2 ∧ w 0 = 2 ∧
    (∀ t ∈ Ico 0 B, HasDerivAt v (v t ^ 4 - w t) t ∧ HasDerivAt w (v t - w t) t) ∧
    Tendsto v (𝓝[<] B) atTop ∧ ∃ L : ℝ, Tendsto w (𝓝[<] B) (𝓝 L) := by
  have hz : InSpikingZone (fun x ↦ x ^ 4) 1 0 2 2 := by
    refine ⟨by norm_num, fun x hx ↦ ?_⟩
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x - 2)]
  have hg : ∀ᶠ x : ℝ in atTop, 1 * x ^ (4 : ℝ) ≤ x ^ 4 := by simp
  obtain ⟨B, hB, v, w, hv0, hw0, hd, hl⟩ := exists_finite_spike (I := fun _ ↦ 0)
    (s := 0) (a := 1) (by fun_prop) continuous_const zero_le_one zero_le_one
    (fun _ _ ↦ le_rfl) hz zero_lt_one (by norm_num) hg
  have hz' : InSpikingZone (fun x ↦ x ^ 4) 1 0 (v 0) (w 0) := by rwa [hv0, hw0]
  have hw := adaptation_limit_at_spike (I := fun _ ↦ 0) hB zero_le_one zero_le_one hz'
    (fun _ _ ↦ le_rfl) (fun t ht ↦ (hd t ht).1) (fun t ht ↦ (hd t ht).2) hl
    (by fun_prop) zero_lt_one (by norm_num) hg
  exact ⟨B, hB, v, w, hv0, hw0, by simpa only [add_zero, one_mul] using hd, hl, hw⟩

namespace AdaptiveIAFTest

/-- For `F(x) = x²`, `a = b = 1` and `I₀ = 1/2`, there exist a smooth current, a global solution
of the two ODEs, and an open interval about zero on which `I > I₀`. The state at zero is in the
strict spiking zone, but `|v| ≤ 2` everywhere, so `v` does not explode at any finite future time.

Sources: counterexample derived here to extending the local current bound in J. Touboul,
*On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*, arXiv:1008.1954,
Theorem 2(ii), beyond the interval on which it holds. -/
theorem bounded_solution_of_local_current_bound :
    ∃ v w I : ℝ → ℝ, ContDiff ℝ ∞ I ∧
      (∀ t, HasDerivAt v (v t ^ 2 - w t + I t) t ∧ HasDerivAt w (v t - w t) t) ∧
      InSpikingZone (fun x ↦ x ^ 2) 1 (1 / 2) (v 0) (w 0) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, 1 / 2 < I t) ∧ (∀ t, |v t| ≤ 2) ∧
      ∀ T : ℝ, ¬ Tendsto v (𝓝[<] T) atTop := by
  let v (t : ℝ) := 2 * Real.sin t
  let w (t : ℝ) := Real.sin t - Real.cos t
  let I (t : ℝ) := Real.cos t + Real.sin t - 4 * Real.sin t ^ 2
  have hc : ContDiff ℝ ∞ I := by dsimp [I]; fun_prop
  have hbound (t : ℝ) : |v t| ≤ 2 := by
    change |2 * Real.sin t| ≤ 2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_le.mpr ⟨Real.neg_one_le_sin t, Real.sin_le_one t⟩]
  refine ⟨v, w, I, hc, ?_, ?_, ?_, hbound, ?_⟩
  · intro t
    constructor
    · exact ((Real.hasDerivAt_sin t).const_mul 2).congr_deriv (by dsimp [v, w, I]; ring)
    · exact ((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).congr_deriv
        (by dsimp [v, w]; ring)
  · constructor
    · norm_num [v, w]
    · intro x _
      nlinarith [sq_nonneg (x - 1 / 2)]
  · have hI : (1 : ℝ) / 2 < I 0 := by norm_num [I]
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuous.continuousAt.eventually (lt_mem_nhds hI))
    exact ⟨ε, hε, fun t ht ↦ he (by simpa only [Real.dist_eq, sub_zero, abs_lt, mem_Ioo] using ht)⟩
  · intro T h
    obtain ⟨t, ht⟩ := (h.eventually_gt_atTop 2).exists
    exact (not_lt_of_ge ((le_abs_self _).trans (hbound t))) ht

end AdaptiveIAFTest
