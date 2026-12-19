/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-saturating total ligand under depletion

For one-step binding `R + L ⇌ RL` in a closed system, `halfSaturating_totalLigand` shows that half
of the receptor is occupied exactly when the total ligand is `EC₅₀ = K_d + R_T / 2`, computes the
free ligand and the ligand depletion there, and finds the depletion in the limit of vanishing
total ligand.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.HalfSaturatingTotalLigand

open Filter Topology

/-- The depletion `x / L_T` of the exact equilibrium tends to `R_T / (K_d + R_T)` as `L_T → 0⁺`. -/
private theorem depletion_tendsto {RT Kd : ℝ} (hRT : 0 < RT) (hKd : 0 < Kd) :
    Tendsto (fun LT : ℝ =>
      (RT + LT + Kd - √((RT + LT + Kd) ^ 2 - 4 * RT * LT)) / 2 / LT) (𝓝[>] 0)
      (𝓝 (RT / (Kd + RT))) := by
  let h : ℝ → ℝ := fun LT =>
    2 * RT / (RT + LT + Kd + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT)))
  have hcont : ContinuousAt h 0 := by
    have hd : ContinuousAt (fun LT : ℝ =>
        RT + LT + Kd + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT))) 0 := by
      fun_prop
    exact continuousAt_const.div hd (by positivity)
  have h0 : h 0 = RT / (Kd + RT) := by
    simp only [h]
    have : (RT - 0) ^ 2 + Kd * (Kd + 2 * RT + 2 * 0) = (RT + Kd) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  rw [← h0]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with LT hLT
  have hLT : 0 < LT := hLT
  have hDeq : (RT + LT + Kd) ^ 2 - 4 * RT * LT =
      (RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT) := by ring
  have hD0 : 0 ≤ (RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT) := by positivity
  have hsq := Real.sq_sqrt hD0
  have hsqrt := Real.sqrt_nonneg ((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT))
  have hden : 0 < RT + LT + Kd + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT)) := by
    linarith
  simp only [h]
  rw [hDeq, div_div, div_eq_div_iff hden.ne' (by positivity)]
  nlinarith [hsq]

/-- **Half-saturating total ligand under depletion.** Let `R_T > 0` be the total receptor and
`K_d > 0` the dissociation constant of one-step binding `R + L ⇌ RL`, and let
`EC₅₀ = K_d + R_T / 2`. Call `([R], [L], [RL])` an equilibrium at total ligand `L_T ≥ 0` if
`[R], [L], [RL] ≥ 0`, `[R] + [RL] = R_T`, `[L] + [RL] = L_T` and `K_d [RL] = [R] [L]`, and let
`δ = [RL] / L_T` be the ligand depletion. Then:

1. for every equilibrium at total ligand `L_T`, `[RL] = R_T / 2` if and only if `L_T = EC₅₀`;
   equivalently `K_d = EC₅₀ - R_T / 2`, and `EC₅₀ / K_d = 1 + R_T / (2 K_d)`;
2. for every equilibrium at total ligand `L_T = EC₅₀`, `[L] = K_d` and
   `δ = R_T / (2 K_d + R_T)`;
3. the depletion `x / L_T` of the equilibrium complex concentration
   `x = (S - √(S² - 4 R_T L_T)) / 2`, `S = R_T + L_T + K_d`, tends to `R_T / (K_d + R_T)` as
   `L_T → 0⁺`.

Source: E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and
interpretation", British Journal of Pharmacology 161(6) (2010), 1219–1237,
https://doi.org/10.1111/j.1476-5381.2009.00604.x, "The effect of radioligand depletion on
tracer association and equilibrium binding". -/
theorem halfSaturating_totalLigand {RT Kd : ℝ} (hRT : 0 < RT) (hKd : 0 < Kd) :
    let EC50 := Kd + RT / 2
    (∀ LT r l x : ℝ, 0 ≤ LT → 0 ≤ r → 0 ≤ l → 0 ≤ x → r + x = RT → l + x = LT →
      Kd * x = r * l → (x = RT / 2 ↔ LT = EC50)) ∧
    Kd = EC50 - RT / 2 ∧ EC50 / Kd = 1 + RT / (2 * Kd) ∧
    (∀ r l x : ℝ, 0 ≤ r → 0 ≤ l → 0 ≤ x → r + x = RT → l + x = EC50 →
      Kd * x = r * l → l = Kd ∧ x / EC50 = RT / (2 * Kd + RT)) ∧
    Tendsto (fun LT : ℝ =>
      (RT + LT + Kd - √((RT + LT + Kd) ^ 2 - 4 * RT * LT)) / 2 / LT) (𝓝[>] 0)
      (𝓝 (RT / (Kd + RT))) := by
  intro EC50
  -- At total ligand `EC₅₀` the only admissible complex concentration is `R_T / 2`.
  have hhalf (r l x : ℝ) (hr : 0 ≤ r) (hl : 0 ≤ l) (hx : 0 ≤ x) (h1 : r + x = RT)
      (h2 : l + x = EC50) (h3 : Kd * x = r * l) : x = RT / 2 := by
    have hq : (x - RT / 2) * (x - (RT + 2 * Kd)) = 0 := by
      have hr' : r = RT - x := by linarith
      have hl' : l = EC50 - x := by linarith
      rw [hr', hl'] at h3
      simp only [EC50] at h3
      nlinarith
    rcases mul_eq_zero.mp hq with h | h
    · linarith
    · nlinarith
  refine ⟨fun LT r l x _ hr hl hx h1 h2 h3 => ⟨fun hxh => ?_, fun hLT => ?_⟩, by simp [EC50],
    ?_, fun r l x hr hl hx h1 h2 h3 => ?_, depletion_tendsto hRT hKd⟩
  · -- `[R] = R_T / 2 > 0`, so `[L] = K_d`.
    have hr' : r = RT / 2 := by linarith
    rw [hr', hxh] at h3
    have hl' : l = Kd := by
      have : RT / 2 * (Kd - l) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    simp only [EC50]
    linarith
  · exact hhalf r l x hr hl hx h1 (by rw [h2, hLT]) h3
  · simp only [EC50]
    field_simp
  · have hx' := hhalf r l x hr hl hx h1 h2 h3
    refine ⟨by simp only [EC50] at h2; linarith, ?_⟩
    rw [hx']
    simp only [EC50]
    field_simp

end Domains.Biology.Biochemistry.HalfSaturatingTotalLigand
