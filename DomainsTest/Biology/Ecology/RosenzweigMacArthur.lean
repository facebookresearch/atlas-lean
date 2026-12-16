/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RosenzweigMacArthur
import Mathlib.Tactic.NormNum

/-!
# Tests for the Rosenzweig–MacArthur model

* With `γ = K = m = a = y = 1` and `D₀ = 2`, so that `m < D₀`, the predator-free equilibrium
  `(1, 0)` is a zero of the field, and every solution with positive initial densities converges to
  it (`tendsto_preyOnly`).
* With `γ = a = y = D₀ = 1` and `m = 2`, the break-even prey density is `λ = 1`; for `K = 1` this is
  the boundary case `K = λ` of case (i), which `tendsto_preyOnly` covers.
* With `γ = a = y = D₀ = 1`, `m = 2` and `K = 2`, so that `λ = 1 < K`, the coexistence equilibrium
  is `(1, 1/2)`, a zero of the field; the constant solution there has positive densities and does
  not converge to `(K, 0) = (2, 0)`, so the hypothesis `K ≤ λ` of case (i) cannot be dropped.
* For these parameters `λ = 1 < K = 2 ≤ a + 2λ = 3`, so case (ii) applies: every solution with
  positive initial densities converges to `(1, 1/2)` (`tendsto_coexistenceEq`), and
  `γ λ (1 - λ / K) = D₀ x* / y = 1/2`. With `K = 3 = a + 2λ`, the Hopf threshold, every such
  solution converges to `(1, 2/3)`.
* Along that constant solution the total biomass `S + x / y = 3/2` stays below the bound
  `max (3/2, K (γ + D₀)² / (4 γ D₀)) = 2` of `fst_add_snd_div_le`, the predator density `1/2` below
  `y max (3/2, 2) = 2` (`snd_le_mul_max`), and the prey density `1` is
  eventually at most `K + ε` for every `ε > 0`, as `eventually_fst_le` gives; with `ε = 1/2`,
  `1 ≤ 5/2`.
-/

namespace DomainsTest.Biology.Ecology.RosenzweigMacArthur

open Filter Topology
open Domains.Biology.Ecology.RosenzweigMacArthur

/-! ### A predator that cannot grow: `m < D₀` -/

-- `γ = K = m = a = y = 1` and `D₀ = 2`.
private def p₁ : Params where
  γ := 1
  K := 1
  m := 1
  a := 1
  y := 1
  D₀ := 2
  γ_pos := one_pos
  K_pos := one_pos
  m_pos := one_pos
  a_pos := one_pos
  y_pos := one_pos
  D₀_pos := two_pos

example : p₁.field (1, 0) = (0, 0) := by
  norm_num [Params.field, p₁]

example (z : ℝ → ℝ × ℝ) (hz : p₁.IsSolution z) (h₁ : 0 < (z 0).1) (h₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (1, 0)) :=
  p₁.tendsto_preyOnly (Or.inl (by norm_num [p₁])) z hz h₁ h₂

/-! ### The boundary case `K = λ` -/

-- `γ = K = a = y = D₀ = 1` and `m = 2`.
private def p₂ : Params where
  γ := 1
  K := 1
  m := 2
  a := 1
  y := 1
  D₀ := 1
  γ_pos := one_pos
  K_pos := one_pos
  m_pos := two_pos
  a_pos := one_pos
  y_pos := one_pos
  D₀_pos := one_pos

example : p₂.lam = 1 := by
  norm_num [Params.lam, p₂]

example (z : ℝ → ℝ × ℝ) (hz : p₂.IsSolution z) (h₁ : 0 < (z 0).1) (h₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (1, 0)) :=
  p₂.tendsto_preyOnly (Or.inr ⟨by norm_num [p₂], by norm_num [Params.lam, p₂]⟩) z hz h₁ h₂

/-! ### Coexistence: `λ < K` -/

-- `γ = a = y = D₀ = 1`, `m = 2` and `K = 2`.
private def p₃ : Params where
  γ := 1
  K := 2
  m := 2
  a := 1
  y := 1
  D₀ := 1
  γ_pos := one_pos
  K_pos := two_pos
  m_pos := two_pos
  a_pos := one_pos
  y_pos := one_pos
  D₀_pos := one_pos

private theorem coexistenceEq_p₃ : p₃.coexistenceEq = (1, 1 / 2) := by
  norm_num [Params.coexistenceEq, Params.lam, p₃]

private theorem field_p₃ : p₃.field (1, 1 / 2) = (0, 0) := by
  norm_num [Params.field, p₃]

-- The constant solution at `(1, 1/2)`.
private theorem isSolution_p₃ : p₃.IsSolution fun _ => ((1 : ℝ), (1 / 2 : ℝ)) := fun t _ => by
  rw [field_p₃]
  exact hasDerivAt_const t _

-- It has positive densities and does not converge to `(K, 0)`.
example : ¬ Tendsto (fun _ : ℝ => ((1 : ℝ), (1 / 2 : ℝ))) atTop (𝓝 (p₃.K, 0)) := by
  intro h
  have := tendsto_nhds_unique tendsto_const_nhds h
  norm_num [p₃] at this

example : ¬ (p₃.m ≤ p₃.D₀ ∨ (p₃.D₀ < p₃.m ∧ p₃.K ≤ p₃.lam)) := by
  norm_num [Params.lam, p₃]

-- The total biomass bound along the constant solution.
example : (1 : ℝ) + 1 / 2 / p₃.y ≤
    max ((1 : ℝ) + 1 / 2 / p₃.y) (p₃.K * (p₃.γ + p₃.D₀) ^ 2 / (4 * p₃.γ * p₃.D₀)) :=
  isSolution_p₃.fst_add_snd_div_le (t := 0) le_rfl

example : max ((1 : ℝ) + 1 / 2 / p₃.y) (p₃.K * (p₃.γ + p₃.D₀) ^ 2 / (4 * p₃.γ * p₃.D₀)) = 2 := by
  norm_num [p₃]

-- The predator bound `x ≤ y max (S(0) + x(0) / y, K (γ + D₀)² / (4 γ D₀))`, here `1/2 ≤ 2`.
example : (1 / 2 : ℝ) ≤
    p₃.y * max ((1 : ℝ) + 1 / 2 / p₃.y) (p₃.K * (p₃.γ + p₃.D₀) ^ 2 / (4 * p₃.γ * p₃.D₀)) :=
  isSolution_p₃.snd_le_mul_max (by norm_num) (t := 0) le_rfl

-- The eventual bound on the prey density along the constant solution.
example : ∀ᶠ _t : ℝ in atTop, (1 : ℝ) ≤ p₃.K + 1 / 2 :=
  isSolution_p₃.eventually_fst_le (by norm_num) (by norm_num) (by norm_num)

example : p₃.K + 1 / 2 = 5 / 2 := by
  norm_num [p₃]

/-! ### Case (ii): `λ < K ≤ a + 2λ` -/

-- For `p₃`, `λ = 1 < K = 2 ≤ a + 2λ = 3`, so every solution with positive initial densities
-- converges to `(1, 1/2)`.
example (z : ℝ → ℝ × ℝ) (hz : p₃.IsSolution z) (h₁ : 0 < (z 0).1) (h₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (1, 1 / 2)) := by
  have h := (p₃.tendsto_coexistenceEq (by norm_num [p₃]) (by norm_num [Params.lam, p₃])
    (by norm_num [Params.lam, p₃])).2.2 z hz h₁ h₂
  rwa [coexistenceEq_p₃] at h

-- At the coexistence point the prey's growth balances predation: `γ λ (1 - λ / K) = D₀ x* / y`,
-- here `1/2 = 1/2`.
example : p₃.γ * p₃.lam * (1 - p₃.lam / p₃.K) = 1 / 2 ∧
    p₃.D₀ * p₃.coexistenceEq.2 / p₃.y = 1 / 2 := by
  rw [coexistenceEq_p₃]
  norm_num [Params.lam, p₃]

-- `γ = a = y = D₀ = 1`, `m = 2` and `K = 3`: the Hopf threshold `K = a + 2λ`.
private def p₄ : Params where
  γ := 1
  K := 3
  m := 2
  a := 1
  y := 1
  D₀ := 1
  γ_pos := one_pos
  K_pos := three_pos
  m_pos := two_pos
  a_pos := one_pos
  y_pos := one_pos
  D₀_pos := one_pos

example : p₄.lam = 1 ∧ p₄.K = p₄.a + 2 * p₄.lam ∧ p₄.coexistenceEq = (1, 2 / 3) := by
  norm_num [Params.coexistenceEq, Params.lam, p₄]

-- At the Hopf threshold, every solution with positive initial densities still converges to the
-- coexistence equilibrium `(1, 2/3)`.
example (z : ℝ → ℝ × ℝ) (hz : p₄.IsSolution z) (h₁ : 0 < (z 0).1) (h₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (1, 2 / 3)) := by
  have h := (p₄.tendsto_coexistenceEq (by norm_num [p₄]) (by norm_num [Params.lam, p₄])
    (by norm_num [Params.lam, p₄])).2.2 z hz h₁ h₂
  have he : p₄.coexistenceEq = (1, 2 / 3) := by norm_num [Params.coexistenceEq, Params.lam, p₄]
  rwa [he] at h

end DomainsTest.Biology.Ecology.RosenzweigMacArthur
