/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.FluidDynamics.TaylorArisDispersion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
public section

/-!
# Concrete Taylor–Aris dispersion tests

`PhyslibExtTest.FluidDynamics.TaylorArisDispersion.forward` checks a nonzero interior
gradient, the radius and diffusivity scaling of the flux coefficient, strict enhancement,
and reversal of a corrector.
`PhyslibExtTest.FluidDynamics.TaylorArisDispersion.reverse` checks actual reversed pipe flow.
`PhyslibExtTest.FluidDynamics.TaylorArisDispersion.still` checks the no-flow case on a tube
with positive radius and diffusivity.
-/

open Set

namespace PhyslibExtTest.FluidDynamics.TaylorArisDispersion

private theorem forward :
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity 8 1 2
      (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2
    ∃ χ : ℝ → ℝ,
      derivWithin χ (Icc 0 2) 1 = -(1 / 2 : ℝ) ∧
      3 + (1 / 2) * (∫ r in (0 : ℝ)..2, r * ((u r - 4) * χ r)) = 31 / 9 ∧
      3 < 3 + (1 / 2) * (∫ r in (0 : ℝ)..2, r * ((u r - 4) * χ r)) ∧
      3 * ((1 / 2) * (∫ r in (0 : ℝ)..2, r * derivWithin χ (Icc 0 2) r ^ 2)) = 4 / 9 ∧
      ContDiffOn ℝ 2 (fun r => -χ r) (Icc 0 2) ∧
      (∀ r ∈ Ioo 0 2,
        -3 * deriv (fun s => s * derivWithin (fun t => -χ t) (Icc 0 2) s) r =
          r * (-u r + 4)) ∧
      3 + (1 / 2) * (∫ r in (0 : ℝ)..2, r * ((-u r + 4) * -χ r)) = 31 / 9 := by
  have hm : FlowCoordinateBernoulli.pipeMeanVelocity 8 1 2 0 = 4 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq (by norm_num) (by norm_num)]
    norm_num
  have h := PhyslibExt.Chemistry.taylorAris_dispersion (μ := 1) (R := 2) (D := 3) 8 4 0
    (by norm_num) (by norm_num) (by norm_num) hm
  dsimp only at h ⊢
  rcases h with ⟨_, ⟨χ, hc⟩, _, hall⟩
  rcases hall χ hc with ⟨hg, he, hf, _, _, _, hr, hrev⟩
  have hmid := hg 1 (by norm_num)
  norm_num at hmid
  norm_num only [one_pow, one_mul, mul_one, div_one, sub_neg_eq_add, neg_one_mul]
    at hf he hr hrev
  refine ⟨χ, hmid, hf, ?_, ?_, hr.1, hr.2.1, ?_⟩
  · linarith
  · linarith
  · linarith

private theorem reverse :
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity (-8) 1 1
      (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2
    ∃ χ : ℝ → ℝ,
      derivWithin χ (Icc 0 1) (1 / 2) = (3 / 16 : ℝ) ∧
      1 + 2 * (∫ r in (0 : ℝ)..1, r * ((u r + 1) * χ r)) = 49 / 48 ∧
      1 < 1 + 2 * (∫ r in (0 : ℝ)..1, r * ((u r + 1) * χ r)) := by
  have hm : FlowCoordinateBernoulli.pipeMeanVelocity (-8) 1 1 0 = -1 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq (by norm_num) (by norm_num)]
    norm_num
  have h := PhyslibExt.Chemistry.taylorAris_dispersion (μ := 1) (R := 1) (D := 1) (-8) (-1) 0
    (by norm_num) (by norm_num) (by norm_num) hm
  dsimp only at h ⊢
  rcases h with ⟨_, ⟨χ, hc⟩, _, hall⟩
  rcases hall χ hc with ⟨hg, _, hf, _, hp, _⟩
  have hmid := hg (1 / 2) (by norm_num)
  norm_num at hmid
  norm_num only [one_pow, one_mul, mul_one, div_one, sub_neg_eq_add, neg_one_mul] at hf hp
  exact ⟨χ, hmid, hf, hp trivial⟩

private theorem still :
    let u : ℝ → ℝ := fun r => FlowCoordinateBernoulli.pipePoiseuilleVelocity 0 1 1
      (FlowCoordinateBernoulli.crossSectionPoint 0 (r, 0)) 2
    ∃ χ : ℝ → ℝ,
      (∀ r ∈ Icc 0 1, derivWithin χ (Icc 0 1) r = 0) ∧
      1 + 2 * (∫ r in (0 : ℝ)..1, r * (u r * χ r)) = 1 := by
  have hm : FlowCoordinateBernoulli.pipeMeanVelocity 0 1 1 0 = 0 := by
    rw [FlowCoordinateBernoulli.pipeMeanVelocity_eq (by norm_num) (by norm_num)]
    norm_num
  have h := PhyslibExt.Chemistry.taylorAris_dispersion (μ := 1) (R := 1) (D := 1) 0 0 0
    (by norm_num) (by norm_num) (by norm_num) hm
  dsimp only at h ⊢
  rcases h with ⟨_, ⟨χ, hc⟩, _, hall⟩
  rcases hall χ hc with ⟨hg, _, _, _, _, hz, _⟩
  refine ⟨χ, ?_, ?_⟩
  · intro r hr
    simpa using hg r hr
  · simpa using hz rfl

end PhyslibExtTest.FluidDynamics.TaylorArisDispersion
