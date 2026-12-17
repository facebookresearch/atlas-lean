/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.FilamentAngleBistability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete filament-angle bistability tests

The tests apply `WantedExt.Biology.FilamentAngleBistabilityWanted.filament_angle_bistability`
with twisting stiffnesses `1` and `20`, equilibrium and activation angles `1` and `2`, and
constant multiplier `1`. They construct all three unperturbed constant angular trajectories
and exercise all four equilibria, both stable angles, both unstable angles, forward existence
from an interior angle, and edge motion for each of two nonzero force imbalances.

## Main results

`DomainsTest.Biology.Dynamics.FilamentAngleBistability.concrete_myosin` checks the strict stiffness
hypothesis for these parameters.

## References

S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced
bistability of lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22,
Lemma 1 and Theorem 2, https://doi.org/10.1007/s00285-016-1008-2.
-/

namespace DomainsTest.Biology.Dynamics.FilamentAngleBistability

open WantedExt.Biology.FilamentAngleBistabilityWanted
open MathlibExt.Dynamics.EquilibriumStability

private theorem concrete_myosin : (20 : ℝ) / 1 >
    (2 + Real.pi - 2 * 1 + 2 * Real.sqrt ((Real.pi - 1) * (2 - 1))) /
      (Real.pi - 2) ^ 2 := by
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  have hs := Real.sq_sqrt (show 0 ≤ (Real.pi - 1) * (2 - 1) by linarith)
  have hs0 := Real.sqrt_nonneg ((Real.pi - 1) * (2 - 1))
  have hs2 : Real.sqrt ((Real.pi - 1) * (2 - 1)) < 2 := by nlinarith
  simp only [div_one]
  change _ < (20 : ℝ)
  apply (div_lt_iff₀ (sq_pos_of_pos (show 0 < Real.pi - 2 by linarith))).mpr
  nlinarith [sq_nonneg (Real.pi - 3)]

example : ∃ b c : ℝ, c < b ∧ b < (Real.pi - 2) / 2 ∧ 0 < c ∧
    IsAngleSolution (angleField (fun _ => 1) 1 20 1 2 0 0)
      (fun _ => (Real.pi - 1) / 2) ∧
    IsAngleSolution (angleField (fun _ => 1) 1 20 1 2 0 0) (fun _ => b) ∧
    IsAngleSolution (angleField (fun _ => 1) 1 20 1 2 0 0) (fun _ => c) := by
  obtain ⟨a, b, c, ha, hatop, haBar, hbBar, hcb, hc0, hzeros, -, -, -⟩ :=
    (filament_angle_bistability 1 20 1 2 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num)
      concrete_myosin (fun _ => 1) continuousOn_const (by intros; norm_num)).1
  have hcDom : c ∈ angleDomain := ⟨hc0.le, by linarith⟩
  have hbDom : b ∈ angleDomain := ⟨by linarith, by linarith⟩
  have haDom : a ∈ angleDomain := ⟨by linarith [Real.pi_gt_three], hatop.le⟩
  have hconst (x : ℝ) (hx : x ∈ angleDomain) (hx0 : twistingTorque 1 20 1 2 x = 0) :
      IsAngleSolution (angleField (fun _ => 1) 1 20 1 2 0 0) (fun _ => x) := by
    intro t _
    refine ⟨hx, ?_⟩
    simpa [angleField, hx0] using hasDerivWithinAt_const t (Set.Ici 0) x
  refine ⟨b, c, hcb, hbBar, hc0, ?_, ?_, ?_⟩
  · rw [← ha]
    exact hconst a haDom ((hzeros a ⟨by linarith [haBar, Real.pi_gt_three], hatop⟩).mpr
      (Or.inl rfl))
  · exact hconst b hbDom ((hzeros b ⟨by linarith, by linarith⟩).mpr (Or.inr (Or.inl rfl)))
  · exact hconst c hcDom ((hzeros c ⟨hc0, by linarith⟩).mpr (Or.inr (Or.inr rfl)))

example : ∃ ε : ℝ, 0 < ε ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let f := σ * ε / 2
    let F := angleField (fun _ => 1) 1 20 1 2 f 0
    ∃ a b c : ℝ, 0 < c ∧ c < b ∧ b < (Real.pi - 2) / 2 ∧
      (Real.pi - 2) / 2 < a ∧ a < Real.pi / 2 ∧
      F (Real.pi / 2) = 0 ∧ F a = 0 ∧ F b = 0 ∧ F c = 0 ∧
      IsAsymptoticallyStable F a ∧ IsAsymptoticallyStable F c ∧
      ¬ IsLyapunovStable (IsAngleSolution F) (Real.pi / 2) angleDomain ∧
      ¬ IsLyapunovStable (IsAngleSolution F) b angleDomain ∧
      (∃ p : ℝ → ℝ, IsAngleSolution F p ∧ p 0 = (b + c) / 2) ∧
      IsEdgeSolution 1 1 1 f 0 (fun _ => c) (fun t => 1 + edgeVelocity 1 1 1 f 0 c * t) ∧
      (∀ y : ℝ → ℝ, IsEdgeSolution 1 1 1 f 0 (fun _ => a) y →
        ∀ t : ℝ, 0 ≤ t → y t = y 0 + edgeVelocity 1 1 1 f 0 a * t) := by
  obtain ⟨ε, hε, hsmall⟩ :=
    (filament_angle_bistability 1 20 1 2 1 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by linarith [Real.pi_gt_three]) (by norm_num) (by norm_num)
      concrete_myosin (fun _ => 1) continuousOn_const (by intros; norm_num)).2
  refine ⟨ε, hε, ?_⟩
  intro σ hσ
  have hf : |σ * ε / 2 - 0| < ε := by
    rcases hσ with rfl | rfl
    · rw [one_mul, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    · simp only [neg_one_mul, neg_div, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      linarith
  obtain ⟨a, b, c, -, hatop, haBar, hbBar, hcb, hc0, hzeros, hexists,
    hsa, hsc, hu, hub, hedge⟩ := hsmall (σ * ε / 2) 0 hf
  have hstat (x : ℝ) (hx : x ∈ angleDomain)
      (heq : x = Real.pi / 2 ∨ x = a ∨ x = b ∨ x = c) := (hzeros x hx).mpr heq
  refine ⟨a, b, c, hc0, hcb, hbBar, haBar, hatop,
    hstat _ ⟨(half_pos Real.pi_pos).le, le_rfl⟩ (Or.inl rfl),
    hstat a ⟨by linarith [Real.pi_gt_three], hatop.le⟩ (Or.inr (Or.inl rfl)),
    hstat b ⟨by linarith, by linarith⟩ (Or.inr (Or.inr (Or.inl rfl))),
    hstat c ⟨hc0.le, by linarith⟩ (Or.inr (Or.inr (Or.inr rfl))), hsa, hsc, hu, hub,
    hexists ((b + c) / 2) ⟨by linarith, by linarith⟩,
    (hedge c (Or.inr rfl)).1 1, (hedge a (Or.inl rfl)).2⟩

end DomainsTest.Biology.Dynamics.FilamentAngleBistability
