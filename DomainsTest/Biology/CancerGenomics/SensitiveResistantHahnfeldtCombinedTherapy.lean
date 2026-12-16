/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldtCombinedTherapy

/-!
# Tests for the combined statement of the sensitive–resistant Hahnfeldt model

Each part of `Params.wellPosed_and_steadyState_stable` is applied: invariance under a bounded
switched-on chemotherapy schedule, global existence under a continuous periodic schedule, the
steady-state facts at the doses `u = 0`, `v = 1` of a parameter set with margin `8 > 0`, and the
absence of a positive steady state at `u = 0`, `v = 5`, where the margin is `0`.
-/

open Real Set

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SensitiveResistantHahnfeldtCombinedTherapy

open Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt

/-- Rates `λ₁ = λ₂ = τ₁ = τ₂ = μ = β₁ = β = 1`, `b = 11`, `d = 2`, `γ = 2`. -/
noncomputable def p₀ : Params where
  lam₁ := 1
  lam₂ := 1
  τ₁ := 1
  τ₂ := 1
  μ := 1
  b := 11
  d := 2
  β₁ := 1
  β := 1
  γ := 2
  lam₁_pos := one_pos
  lam₂_pos := one_pos
  τ₁_pos := one_pos
  τ₂_pos := one_pos
  b_pos := by norm_num
  d_pos := by norm_num
  μ_nonneg := zero_le_one
  β₁_nonneg := zero_le_one
  β_nonneg := zero_le_one
  γ_nonneg := by norm_num

theorem p₀_margin : 0 < p₀.margin 0 1 := by
  have hR : p₀.ratio 0 = 1 := by
    have h : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₀, h]
  rw [Params.margin, Params.logRatio, hR]
  norm_num [p₀]

/-- Invariance: a schedule switched on at `t = 1`, with `0 ≤ u ≤ 1` and `v = 0`. -/
example {x : ℝ → Fin 3 → ℝ} {T : ℝ}
    (hx : ∀ t ∈ Ico 0 T, HasDerivAt x (p₀.field (if 1 < t then 1 else 0) 0 (x t)) t)
    (h0 : ∀ i, 0 < x 0 i) : ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i :=
  p₀.wellPosed_and_steadyState_stable.1 (fun t => if 1 < t then 1 else 0) (fun _ => 0) x T 1 0
    (fun t _ => by split_ifs <;> norm_num) (fun _ _ => ⟨le_rfl, le_rfl⟩) hx h0

/-- Global existence under `u(t) = 1 + cos t`, `v(t) = 2`. -/
example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![1, 1, 1] ∧
    ∀ t, 0 ≤ t → HasDerivAt x (p₀.field (1 + Real.cos t) 2 (x t)) t ∧ ∀ i, 0 < x t i :=
  p₀.wellPosed_and_steadyState_stable.2.1 (fun t => 1 + Real.cos t) (fun _ => 2) (by fun_prop)
    continuous_const (fun t _ => by linarith [Real.neg_one_le_cos t]) (fun _ _ => by norm_num)
    ![1, 1, 1] (fun i => by fin_cases i <;> norm_num)

/-- The steady-state part at `u = 0`, `v = 1`: the discriminant and the ratio are positive, a
unique positive steady state exists, and its Jacobian has Routh–Hurwitz coefficients. -/
example : 0 < p₀.disc 0 ∧ 0 < p₀.ratio 0 ∧
    (∃! x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ p₀.field 0 1 x = 0) ∧
    ∃ a₂ a₁ a₀ : ℝ, 0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ := by
  obtain ⟨hΔ, hR, hiff, -, hss⟩ := p₀.wellPosed_and_steadyState_stable.2.2 0 1 le_rfl zero_le_one
  obtain ⟨-, -, -, -, -, ⟨a₂, a₁, a₀, -, h₂, h₀, hlt, -⟩, -⟩ := hss p₀_margin
  exact ⟨hΔ, hR, hiff.2 p₀_margin, a₂, a₁, a₀, h₂, h₀, hlt⟩

/-- The unique positive steady state at `u = 0`, `v = 1` is `Params.steadyState 0 1` (by the
uniqueness clause), and a positive steady state there has a positive margin (by the clause on
every positive steady state). -/
example {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) (hf : p₀.field 0 1 x = 0) :
    x = p₀.steadyState 0 1 ∧ 0 < p₀.margin 0 1 := by
  obtain ⟨-, -, hiff, hall, hss⟩ :=
    p₀.wellPosed_and_steadyState_stable.2.2 0 1 le_rfl zero_le_one
  obtain ⟨hpos, hzero, -⟩ := hss p₀_margin
  exact ⟨(hiff.2 p₀_margin).unique ⟨hx, hf⟩ ⟨hpos, hzero⟩, (hall x hx hf).1⟩

/-- The steady state is locally exponentially stable at `u = 0`, `v = 1`. -/
example : ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r := by
  obtain ⟨-, -, -, -, hss⟩ := p₀.wellPosed_and_steadyState_stable.2.2 0 1 le_rfl zero_le_one
  obtain ⟨-, -, -, -, -, -, δ, C, r, hδ, hC, hr, -⟩ := hss p₀_margin
  exact ⟨δ, C, r, hδ, hC, hr⟩

/-- With the margin at most `0` (here `v = 5`, margin `0`), no positive steady state exists, and
so no unique one. -/
example : (∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) → p₀.field 0 5 x ≠ 0) ∧
    ¬ ∃! x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ p₀.field 0 5 x = 0 := by
  obtain ⟨-, -, hiff, hall, -⟩ :=
    p₀.wellPosed_and_steadyState_stable.2.2 0 5 le_rfl (by norm_num)
  have hR : p₀.ratio 0 = 1 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Params.ratio, Params.disc, Params.quadA, Params.quadB, Params.quadC, p₀, h4]
  have hm : p₀.margin 0 5 = 0 := by
    rw [Params.margin, Params.logRatio, hR]
    norm_num [p₀]
  refine ⟨fun x hx hf => ?_, fun h => ?_⟩
  · have := (hall x hx hf).1
    linarith
  · have := hiff.1 h
    linarith

end DomainsTest.Biology.CancerGenomics.SensitiveResistantHahnfeldtCombinedTherapy
