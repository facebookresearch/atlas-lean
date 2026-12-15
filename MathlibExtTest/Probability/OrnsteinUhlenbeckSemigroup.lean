/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckSemigroup

/-!
# Tests for the Ornstein–Uhlenbeck transition semigroup

The transition over time `0` is the identity, the transition of the identity function is the
mean `e^{-θh} z`, and Kolmogorov's identity holds for the identity function, whose generator is
`x ↦ -θ x`.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory ProbabilityTheory.OrnsteinUhlenbeck

namespace MathlibExtTest.Probability.OrnsteinUhlenbeckSemigroup

example (θ σ : ℝ) (g : ℝ → ℝ) (z : ℝ) : ouSemigroup θ σ g 0 z = g z := ouSemigroup_zero g z

example (θ σ : ℝ) : ouStd θ σ 0 = 0 := ouStd_zero θ σ

/-- The transition of the identity function is the mean `e^{-θh} z`. -/
theorem ouSemigroup_id (θ σ h z : ℝ) : ouSemigroup θ σ id h z = exp (-θ * h) * z := by
  have hi : Integrable (fun n : ℝ => n) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  simp only [ouSemigroup, id]
  rw [integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul (ouStd θ σ h) (fun a : ℝ => a), integral_id_gaussianReal]
  simp

example (θ σ x : ℝ) : ouGen θ σ (fun _ => 1) (fun _ => 0) x = -θ * x := by
  simp [ouGen]

/-- Kolmogorov's identity for the identity function. -/
example {θ σ : ℝ} (hθ : 0 < θ) (hσ : σ ≠ 0) (z : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ouSemigroup θ σ id h z - z =
      ∫ r in (0 : ℝ)..h, ouSemigroup θ σ (ouGen θ σ (fun _ => 1) (fun _ => 0)) r z :=
  ouSemigroup_sub_eq_integral (f := id) hθ hσ (fun x => hasDerivAt_id x)
    (fun _ => hasDerivAt_const _ _) continuous_const (C := 1) (K := 1) zero_le_one
    (fun x => by
      simpa using (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp |x|))
    (fun x => by simp)
    (fun x => by simp only [abs_zero, one_mul]; positivity) z hh

end MathlibExtTest.Probability.OrnsteinUhlenbeckSemigroup
