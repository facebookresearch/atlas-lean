/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OrnsteinUhlenbeckEulerInvariant
import Mathlib.Tactic

/-! # Tests for the invariant law and bias of the OU Euler scheme -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology ProbabilityTheory

namespace MathlibExtTest.Probability.OrnsteinUhlenbeckEulerInvariant

-- A negative stable coefficient: θ=1, σ=2, h=3/2 gives multiplier -1/2, Euler variance 8,
-- and exact stationary variance 2. The characterization quantifies over all probability laws.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ouEulerStepLaw 1 2 (3 / 2) μ = μ ↔ μ = gaussianReal 0 8 := by
  have h := (ouEuler_invariant_and_bias (θ := 1) (σ := 2) (h := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  convert h.2.1 μ using 2
  norm_num

-- Compare with an actual stationary continuous OU marginal at any time, not an assumed variance.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStationaryOrnsteinUhlenbeck 1 2 X P) (t : ℝ≥0) :
    (Var[id; gaussianReal 0 8] - Var[X t; P]) / Var[X t; P] = 3 := by
  rw [(hX.hasLaw_eval t).variance_eq, variance_id_gaussianReal, variance_id_gaussianReal]
  norm_num

-- With θh=1 one Euler step forgets the initial state. Check the update-law API even for a
-- non-Gaussian start, without a variance or integrability hypothesis on that start.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {Y W : Ω → ℝ} (hY : HasLaw Y μ P)
    (hW : HasLaw W (gaussianReal 0 1) P) (hi : IndepFun Y W P) :
    ouEulerStepLaw 1 2 1 μ = gaussianReal 0 4 := by
  have h := (hasLaw_ouEuler_step 1 2 hY hW hi).map_eq.symm
  have hg := (gaussianReal_const_mul hW 2).map_eq
  simp only [NNReal.coe_one, mul_one, sub_self, zero_mul, zero_add] at h
  refine h.trans (hg.trans ?_)
  rw [mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  norm_num

-- A non-Gaussian (indeed singular) starting law cannot be another invariant law.
example : ouEulerStepLaw 1 2 (3 / 2) (Measure.dirac 7) ≠ Measure.dirac 7 := by
  intro h
  have hi := ((ouEuler_invariant_and_bias (θ := 1) (σ := 2) (h := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)).2.1 (Measure.dirac 7) |>.1 h
  have he := congrArg (fun ν : Measure ℝ ↦ ∫ x, x ∂ν) hi
  simp [integral_id_gaussianReal] at he

-- At the threshold the Euler multiplier is -1 and the variance grows exactly linearly.
-- Use the actual Brownian grid increments, not a variance recursion as an assumption.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) : ∃ Y : ℕ → Ω → ℝ, (∀ ω, Y 0 ω = 7) ∧
      (∀ n, Var[Y n; P] = (n : ℝ) * 2) ∧ Tendsto (fun n ↦ Var[Y n; P]) atTop atTop := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let W (k : ℕ) (ω : Ω) := B ((k + 1) * 2) ω - B (k * 2) ω
  let Y : ℕ → Ω → ℝ := Nat.rec (fun _ ↦ 7) (fun k y ω ↦ -y ω + W k ω)
  have hrec (k : ℕ) (ω : Ω) : Y (k + 1) ω = Y k ω - 1 * (2 : ℝ≥0) * Y k ω + 1 * W k ω := by
    change -Y k ω + W k ω = _
    push_cast
    ring
  obtain ⟨hind, hW⟩ := hB.iIndepFun_hasLaw_increments 2
  obtain ⟨_, hv, ht⟩ := ouEuler_unstable_variance (P := P) (θ := 1) (σ := 1) (h := 2) (y := 7)
    (Y := Y) (ΔW := W) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ rfl) hrec hW hind
  refine ⟨Y, fun _ ↦ rfl, fun n ↦ ?_, ht⟩
  have he := (hv n).1
  norm_num [pow_mul] at he
  linarith

end MathlibExtTest.Probability.OrnsteinUhlenbeckEulerInvariant
