/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.PositiveRecurrenceVanishingInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Topology

private noncomputable def halfSwap : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) where
  toFun u i := (1 / 2) * u (!i)
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, mul_add]
  map_smul' c u := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem halfSwap_nonneg (u : Bool → ℝ) (h : 0 ≤ u) : 0 ≤ halfSwap u := by
  intro i
  change 0 ≤ (1 / 2 : ℝ) * u (!i)
  exact mul_nonneg (by norm_num) (h _)

private noncomputable def unitResponse (n : ℕ) : Bool → ℝ :=
  fun _ ↦ 2 - 2 * (1 / 2 : ℝ) ^ n

private theorem unitResponse_zero : unitResponse 0 = 0 := by
  funext i
  norm_num [unitResponse]

private theorem unitResponse_step (k : ℕ) :
    unitResponse (k + 1) = halfSwap (unitResponse k) + (fun _ ↦ 1) := by
  funext i
  simp [unitResponse, halfSwap, Pi.add_apply, pow_succ]
  ring

private theorem unitResponse_bounded (k : ℕ) (i : Bool) : unitResponse k i ≤ 2 := by
  unfold unitResponse
  have h : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

private noncomputable def gap (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private noncomputable def signedState (n : ℕ) (i : Bool) : ℝ :=
  if i then gap n else -gap n
private noncomputable def inputAmplitude (n : ℕ) : ℝ := gap (n + 1) + (1 / 2) * gap n
private noncomputable def signedInput (n : ℕ) (i : Bool) : ℝ :=
  if i then inputAmplitude n else -inputAmplitude n

private theorem signedState_step (k : ℕ) :
    signedState (k + 1) = halfSwap (signedState k) + signedInput k := by
  funext i
  cases i <;> simp [signedState, signedInput, inputAmplitude, halfSwap, Pi.add_apply]

private theorem signedState_bounded (n : ℕ) (i : Bool) : |signedState n i| ≤ 1 := by
  have h0 : 0 ≤ gap n := by unfold gap; positivity
  have den : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h : gap n ≤ 1 := div_le_self zero_le_one den
  cases i <;> simpa [signedState, abs_of_nonneg h0] using h

private theorem signedInput_small : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ i, |signedInput k i| < ε := by
  have f : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have shifted : Tendsto (fun n ↦ gap (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr f
  have h : Tendsto inputAmplitude atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ gap (n + 1) + (1 / 2 : ℝ) * gap n) atTop (𝓝 0)
    simpa only [mul_zero, add_zero] using shifted.add (f.const_mul (1 / 2))
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨N, fun k hk i ↦ ?_⟩
  have small := hN k hk
  rw [Real.dist_eq, sub_zero] at small
  cases i <;> simpa [signedInput] using small

-- The input is signed and not identically zero.
example : signedInput 0 false = -1 := by norm_num [signedInput, inputAmplitude, gap]

example : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ i, |signedState k i| < ε :=
  uniformly_tendsto_zero_of_positive_unit_response (fun _ ↦ halfSwap)
    unitResponse signedState signedInput (fun _ ↦ halfSwap_nonneg) unitResponse_zero
    unitResponse_step signedState_step (by norm_num) unitResponse_bounded
    (fun k _ ↦ ⟨1, zero_le_one, signedState_bounded k⟩) signedInput_small
