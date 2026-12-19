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
# Exact equilibrium binding under ligand depletion

For one-step binding `R + L ⇌ RL` in a closed system with total receptor `R_T`, total ligand
`L_T` and dissociation constant `K_d`, `exactBinding_ligandDepletion` shows that the equilibrium
exists, is unique, and has complex concentration the smaller root of
`x² - (R_T + L_T + K_d) x + R_T L_T = 0`, and that the occupancy tends to the hyperbolic
isotherm in `L_T` as `R_T → 0⁺`.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.ExactBindingLigandDepletion

open Filter Topology

/-- The closed-form equilibrium of exact binding under ligand depletion. -/
private theorem exactBinding_core {RT LT Kd : ℝ} (hRT : 0 < RT) (hLT : 0 ≤ LT)
    (hKd : 0 < Kd) :
    let S := RT + LT + Kd
    let x := (S - √(S ^ 2 - 4 * RT * LT)) / 2
    ((∃! p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
        p.1 + p.2.2 = RT ∧ p.2.1 + p.2.2 = LT ∧ Kd * p.2.2 = p.1 * p.2.1) ∧
      ∀ r l y : ℝ, 0 ≤ r → 0 ≤ l → 0 ≤ y → r + y = RT → l + y = LT → Kd * y = r * l →
        y = x) ∧
    x = 2 * RT * LT / (S + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT))) ∧
    0 ≤ x ∧ x ≤ min RT LT ∧ (x = 0 ↔ LT = 0) ∧
    x = (LT + RT + Kd - √((LT + RT + Kd) ^ 2 - 4 * LT * RT)) / 2 := by
  intro S x
  set D := S ^ 2 - 4 * RT * LT with hD
  have hDeq : D = (RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT) := by simp only [hD, S]; ring
  have hD0 : 0 ≤ D := by rw [hDeq]; positivity
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD0
  have hS : 0 < S := by simp only [S]; positivity
  have hsqrt0 : 0 ≤ √D := Real.sqrt_nonneg _
  -- `x` is a root of the quadratic, and the rationalized form.
  have hroot : x ^ 2 - S * x + RT * LT = 0 := by
    simp only [x]
    nlinarith [hsq]
  have hden : 0 < S + √D := by linarith
  have hrat : x = 2 * RT * LT / (S + √D) := by
    rw [eq_div_iff hden.ne']
    simp only [x]
    nlinarith [hsq]
  -- `x ≤ R_T` and `x ≤ L_T`.
  have hleR : x ≤ RT := by
    have h : LT + Kd - RT ≤ √D := by
      have h1 : (LT + Kd - RT) ^ 2 ≤ D := by
        have : D - (LT + Kd - RT) ^ 2 = 4 * RT * Kd := by simp only [hD, S]; ring
        nlinarith
      exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
    simp only [x, S]
    linarith
  have hleL : x ≤ LT := by
    have h : RT + Kd - LT ≤ √D := by
      have h1 : (RT + Kd - LT) ^ 2 ≤ D := by
        have : D - (RT + Kd - LT) ^ 2 = 4 * LT * Kd := by simp only [hD, S]; ring
        nlinarith
      exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
    simp only [x, S]
    linarith
  have hx0 : 0 ≤ x := by
    rw [hrat]
    positivity
  -- Every admissible solution has complex concentration `x`.
  have huniq (r l y : ℝ) (_ : 0 ≤ r) (_ : 0 ≤ l) (hy : 0 ≤ y) (h1 : r + y = RT)
      (h2 : l + y = LT) (h3 : Kd * y = r * l) : y = x := by
    have hq : y ^ 2 - S * y + RT * LT = 0 := by
      have hr : r = RT - y := by linarith
      have hl : l = LT - y := by linarith
      rw [hr, hl] at h3
      simp only [S]
      linarith
    -- The other root `(S + √D) / 2` exceeds `min R_T L_T ≥ y`.
    have hfac : (y - x) * (y - (S + √D) / 2) = 0 := by
      simp only [x]
      nlinarith [hsq]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · have hyR : y ≤ RT := by linarith
      have hyL : y ≤ LT := by linarith
      have : S / 2 ≤ y := by linarith
      simp only [S] at this
      linarith
  refine ⟨⟨⟨(RT - x, LT - x, x), ⟨by linarith, by linarith, hx0, by ring, by ring, ?_⟩, ?_⟩,
    huniq⟩, by rw [hrat, hDeq], hx0, le_min hleR hleL, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · simp only
    nlinarith [hroot]
  · rintro ⟨r, l, y⟩ ⟨hr, hl, hy, h1, h2, h3⟩
    have hyx := huniq r l y hr hl hy h1 h2 h3
    simp only at hyx h1 h2
    ext <;> simp only <;> linarith
  · rw [hrat, div_eq_zero_iff] at h
    rcases h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact absurd h hRT.ne'
      · exact h
    · exact absurd h hden.ne'
  · rw [hrat, h]
    simp
  · simp only [x, S]
    ring_nf

/-- The negligible-depletion limit of the receptor occupancy. -/
private theorem occupancy_tendsto {LT Kd : ℝ} (hLT : 0 ≤ LT) (hKd : 0 < Kd) :
    Tendsto (fun RT : ℝ =>
      (RT + LT + Kd - √((RT + LT + Kd) ^ 2 - 4 * RT * LT)) / 2 / RT) (𝓝[>] 0)
      (𝓝 (LT / (Kd + LT))) := by
  -- On `R_T > 0` the occupancy equals a function continuous at `0`.
  let h : ℝ → ℝ := fun RT =>
    2 * LT / (RT + LT + Kd + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT)))
  have hcont : ContinuousAt h 0 := by
    have hd : ContinuousAt (fun RT : ℝ =>
        RT + LT + Kd + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT))) 0 := by
      fun_prop
    exact continuousAt_const.div hd (by positivity)
  have h0 : h 0 = LT / (Kd + LT) := by
    simp only [h]
    have : (0 - LT) ^ 2 + Kd * (Kd + 2 * 0 + 2 * LT) = (LT + Kd) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  rw [← h0]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with RT hRT
  have hRT : 0 < RT := hRT
  have hx := (exactBinding_core hRT hLT hKd).2.1
  simp only [h]
  rw [hx]
  field_simp

/-- **Exact equilibrium binding under ligand depletion.** Let `R_T > 0` be the total receptor,
`L_T ≥ 0` the total ligand and `K_d > 0` the dissociation constant of one-step binding
`R + L ⇌ RL`, let `S = R_T + L_T + K_d`, and let `x = (S - √(S² - 4 R_T L_T)) / 2`. Then:

1. the system `[R] + [RL] = R_T`, `[L] + [RL] = L_T`, `K_d [RL] = [R] [L]` has exactly one
   solution `([R], [L], [RL])` with `[R], [L], [RL] ≥ 0`, and its complex concentration is `x`;
2. `x = 2 R_T L_T / (S + √((R_T - L_T)² + K_d (K_d + 2 R_T + 2 L_T)))`;
3. `0 ≤ x ≤ min R_T L_T`, `x = 0` if and only if `L_T = 0`, and `x` is symmetric in `R_T` and
   `L_T`;
4. holding `L_T` and `K_d` fixed, the receptor occupancy `x / R_T`, as a function of `R_T`, tends
   to `L_T / (K_d + L_T)` as `R_T → 0⁺`.

Sources: E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium: validation and
interpretation", British Journal of Pharmacology 161(6) (2010), 1219–1237,
https://doi.org/10.1111/j.1476-5381.2009.00604.x, "The effect of radioligand depletion on
tracer association and equilibrium binding"; I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and
D. Herschlag, "How to measure and evaluate binding affinities", eLife 9 (2020), e57264,
https://doi.org/10.7554/eLife.57264, "Avoid the titration regime" and Appendix 1. -/
theorem exactBinding_ligandDepletion {RT LT Kd : ℝ} (hRT : 0 < RT) (hLT : 0 ≤ LT)
    (hKd : 0 < Kd) :
    (let S := RT + LT + Kd
    let x := (S - √(S ^ 2 - 4 * RT * LT)) / 2
    ((∃! p : ℝ × ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
        p.1 + p.2.2 = RT ∧ p.2.1 + p.2.2 = LT ∧ Kd * p.2.2 = p.1 * p.2.1) ∧
      ∀ r l y : ℝ, 0 ≤ r → 0 ≤ l → 0 ≤ y → r + y = RT → l + y = LT → Kd * y = r * l →
        y = x) ∧
    x = 2 * RT * LT / (S + √((RT - LT) ^ 2 + Kd * (Kd + 2 * RT + 2 * LT))) ∧
    0 ≤ x ∧ x ≤ min RT LT ∧ (x = 0 ↔ LT = 0) ∧
    x = (LT + RT + Kd - √((LT + RT + Kd) ^ 2 - 4 * LT * RT)) / 2) ∧
    Tendsto (fun R : ℝ =>
      (R + LT + Kd - √((R + LT + Kd) ^ 2 - 4 * R * LT)) / 2 / R) (𝓝[>] 0)
      (𝓝 (LT / (Kd + LT))) :=
  ⟨exactBinding_core hRT hLT hKd, occupancy_tendsto hLT hKd⟩

end Domains.Biology.Biochemistry.ExactBindingLigandDepletion
