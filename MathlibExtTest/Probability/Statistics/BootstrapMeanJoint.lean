/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.BootstrapMeanJoint
import Mathlib.Probability.Independence.InfinitePi

/-!
# An off-diagonal test of the bootstrap mean CLT
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction
open MathlibExt.Probability.Statistics.BootstrapWanted

private noncomputable def resampleAverage (ω : ℕ → ℝ) (f : ℝ →ᵇ ℝ) (n m : ℕ) : ℝ :=
  (((n + 1 : ℕ) : ℝ) ^ m)⁻¹ * ∑ I : Fin m → Fin (n + 1),
    f (Real.sqrt m * ((m : ℝ)⁻¹ * ∑ j, ω (I j) -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), ω i))

set_option maxHeartbeats 800000 in
-- Elaborating the composition on the infinite Gaussian product unfolds its coordinate laws.
/-- Draw `k` values from `k² + 1` observations of a Gaussian with nonzero mean and nonunit
variance. Resampling uses the observed mean, and the limiting Gaussian is centered. -/
example : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => gaussianReal 7 4), ∀ f : ℝ →ᵇ ℝ,
    Tendsto (fun k : ℕ => resampleAverage ω f (k ^ 2) k)
      atTop (𝓝 (∫ x, f x ∂gaussianReal 0 4)) := by
  have hcoord (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 7 4) i
  have hL := (memLp_id_gaussianReal' (μ := 7) (v := 4) 2 (by simp)).comp_measurePreserving
    (hcoord 0)
  have hv : variance (fun ω : ℕ → ℝ => ω 0)
      (Measure.infinitePi fun _ : ℕ => gaussianReal 7 4) = ((4 : ℝ≥0) : ℝ) := by
    rw [← variance_id_map (measurable_pi_apply 0).aemeasurable, (hcoord 0).map_eq,
      variance_id_gaussianReal]
  have h := bootstrap_mean_tendsto_gaussianReal
    (P := Measure.infinitePi fun _ : ℕ => gaussianReal 7 4)
    (σsq := 4) (X := fun i (ω : ℕ → ℝ) => ω i)
    measurable_pi_apply (iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 7 4)
      (X := fun _ => id) fun _ => measurable_id)
    (fun i => (hcoord i).hasLaw.identDistrib (hcoord 0).hasLaw) hL hv (by norm_num)
  have hs : Tendsto (fun k : ℕ => k ^ 2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    simpa [sq] using Nat.le_mul_self k
  filter_upwards [h] with ω hω
  exact fun f => (hω f).comp (hs.prodMk tendsto_id)
