/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Package
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Nonexplosion
public import Mathlib.Probability.Distributions.Exponential

/-!
# Almost-sure properties of the noise

Draft. Almost surely under the input law, the steps follow the support of the jump kernel, the
clocks are nonnegative with the first one positive, and the jump times from every population tend
to infinity. On this event the path starts at its initial population.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process

namespace NoiseGood

variable {m : ℕ+}

/-- The good noise set. -/
def NG (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) : Set (Noise m) :=
  {η | (∀ j y, (η j).1 y ∈ (jumpKernel K m b d p G y).support) ∧ (∀ j, 0 ≤ (η j).2) ∧
    (∀ x : Population m, Tendsto
      (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η) atTop atTop) ∧
    0 < (η 0).2}

theorem ae_clock_pos {S : Type*} [MeasurableSpace S] (P : S → PMF S) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, 0 < (ω 0).2 := by
  have h0 : expMeasure 1 (Set.Iic 0) = 0 := by
    have h1 : expMeasure 1 (Set.Iio 0) = 0 := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
      refine (setLIntegral_congr_fun measurableSet_Iio fun x hx => gammaPDF_of_neg hx).trans ?_
      simp
    have h2 : expMeasure 1 {0} = 0 := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton 0)]
      exact setLIntegral_measure_zero _ _ Real.volume_singleton
    rw [← Set.Iio_union_right]
    exact measure_union_null h1 h2
  have hm : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0).2 := (measurable_pi_apply 0).snd
  have : (JumpHold.inputMeasure P) ((fun ω : ℕ → (S → S) × ℝ => (ω 0).2) ⁻¹' Set.Iic 0) = 0 := by
    rw [← Measure.map_apply hm measurableSet_Iic, JumpHold.inputMeasure_map_clock, h0]
  rw [ae_iff]
  have hset : {ω : ℕ → (S → S) × ℝ | ¬ 0 < (ω 0).2} = (fun ω => (ω 0).2) ⁻¹' Set.Iic 0 := by
    ext ω; simp
  rw [hset, this]

theorem ae_NG (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) :
    ∀ᵐ η ∂JumpHold.inputMeasure (jumpKernel K m b d p G), η ∈ NG K m b d p G := by
  filter_upwards [JumpHold.ae_step_mem_support (jumpKernel K m b d p G),
    JumpHold.ae_clock_nonneg (jumpKernel K m b d p G), Nonexplosion.ae_tendsto_jumpTime K m b d p G,
    ae_clock_pos (jumpKernel K m b d p G)] with η h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem noiseOK {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {η : Noise m}
    (hη : η ∈ NG K m b d p G) (x : Population m) : Package.NoiseOK K m b d p G x η :=
  ⟨hη.1, hη.2.1, hη.2.2.1 x⟩

theorem path_zero {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {η : Noise m}
    (hη : η ∈ NG K m b d p G) (x : Population m) :
    populationPath K m b d p G x η 0 = x := by
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have h1 : JumpHold.jumpTime q x η 0 ≤ 0 := by simp [JumpHold.jumpTime]
  have h2 : 0 < JumpHold.jumpTime q x η (0 + 1) := by
    simp only [JumpHold.jumpTime, zero_add, Finset.range_one, Finset.sum_singleton,
      JumpHold.holdingTime]
    exact div_pos hη.2.2.2 (hq0 _)
  unfold populationPath
  rw [JumpHold.path_eq_ctmcJumpChain hq0 hη.2.1 h1 h2]
  rfl

end NoiseGood

end WantedExt.Biology.HamiltonJacobiLimitWanted
