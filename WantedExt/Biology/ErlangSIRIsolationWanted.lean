/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.ErlangSIRIsolationWanted

open MeasureTheory Set

/-- Cumulative infectious-stage coordinates: `x 0 = S` and `x i.succ = Y_{i+1}`. -/
abbrev State (n : ℕ) := Fin (n + 1) → ℝ

/-- The controlled cumulative SIR field, with `S = x 0`, `Yₖ = x k` (so `Yₙ = x (Fin.last n)`),
`μ = n * γ` and predecessor `Y₀ = 0`: `S' = -β * S * Yₙ` and
`Yₖ' = β * S * Yₙ - u * Yₖ - μ * (Yₖ - Yₖ₋₁)` for `k = 1, …, n`.
For the first infectious coordinate this gives `Y₁' = β * S * Yₙ - (μ + u) * Y₁`. -/
noncomputable def field (n : ℕ) (β γ u : ℝ) (x : State n) : State n :=
  Fin.cases (-β * x 0 * x (Fin.last n)) fun i =>
    β * x 0 * x (Fin.last n) - u * x i.succ -
      (n : ℝ) * γ * (x i.succ - if i.val = 0 then 0 else x i.castSucc)

/-- The running cost `A * u + β * S * Yₙ`, with `S = x 0` and `Yₙ = x (Fin.last n)`: the
isolation effort `u` weighted by `A`, the cost of isolation per unit time relative to the cost
of one new infection, plus the new infections per unit time `β * S * Yₙ`. -/
noncomputable def runningCost (n : ℕ) (β A u : ℝ) (x : State n) : ℝ :=
  A * u + β * x 0 * x (Fin.last n)

/-- The control `u`, its trajectory `x` and the time `T` are admissible: `0 < T`; `u` is
integrable on `[0, T]` with `0 ≤ u t ≤ u_max` for almost every `t ∈ [0, T]`; `x` is continuous
on `[0, T]` with `x 0 = x₀`, the field `field n β γ (u t) (x t)` is integrable on `[0, T]`, and
`x t = x₀ + ∫ s in 0..t, field n β γ (u s) (x s)` for every `t ∈ [0, T]` (a Carathéodory
trajectory); `T` is the least `t ≥ 0` with `x t (Fin.last n) = ε` (the first extinction time,
attained); and `runningCost n β A (u t) (x t)` is integrable on `[0, T]`.
`IsLeast` specifies the infimum of the hitting set together with attainment, excluding an empty
hitting set. Integrability of the field and cost excludes totalized nonintegrable integrals. -/
def IsAdmissible (n : ℕ) (β γ u_max A ε : ℝ) (x₀ : State n)
    (u : ℝ → ℝ) (x : ℝ → State n) (T : ℝ) : Prop :=
  0 < T ∧
    IntegrableOn u (Icc 0 T) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ Icc 0 u_max) ∧
    ContinuousOn x (Icc 0 T) ∧
    x 0 = x₀ ∧
    IntervalIntegrable (fun t => field n β γ (u t) (x t)) volume 0 T ∧
    (∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, field n β γ (u s) (x s)) ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ x t (Fin.last n) = ε} T ∧
    IntervalIntegrable (fun t => runningCost n β A (u t) (x t)) volume 0 T

/-- The total cost `∫ t in 0..T, (A * u t + β * S t * Yₙ t)`, the interval integral from `0` to
`T` of `runningCost` along the control `u` and the trajectory `x`, with `S t = x t 0` and
`Yₙ t = x t (Fin.last n)`. In `IsAdmissible`, `T` is the control's own extinction time. -/
noncomputable def cost (n : ℕ) (β A : ℝ) (u : ℝ → ℝ) (x : ℝ → State n) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, runningCost n β A (u t) (x t)

/-- **Existence of an optimal isolation control for the Erlang SIR model.**
For a positive number of stages, positive transmission and recovery rates, nonnegative
isolation cost, `0 < ε < 1`, positive initial susceptibles, and ordered nonnegative cumulative
infectious populations with `Yₙ(0) > ε`, an admissible isolation control attains the minimum
against every admissible competitor, using each control's own trajectory and first extinction
time. The nonnegative finite bound `u_max` makes the control interval nonempty and includes
`u_max = 0`. The `L¹` formulation uses almost-everywhere bounds and integral trajectories;
finite attained extinction and integrability are explicit in `IsAdmissible`.

Source: L. Bolzoni, R. Della Marca and M. Groppi, "On the optimal control of SIR model with
Erlang-distributed infectious period: isolation strategies", Journal of Mathematical Biology
83 (2021), article 36, equations (1)–(8) and Theorem 1,
https://doi.org/10.1007/s00285-021-01668-1. -/
public theorem_wanted exists_optimal_isolation (n : ℕ) (β γ u_max A ε : ℝ) (x₀ : State n)
    (hn : 1 ≤ n) (hβ : 0 < β) (hγ : 0 < γ) (hu_max : 0 ≤ u_max) (hA : 0 ≤ A)
    (hε_pos : 0 < ε) (hε_lt_one : ε < 1) (hS₀ : 0 < x₀ 0)
    (hY₀_nonneg : ∀ i : Fin n, 0 ≤ x₀ i.succ)
    (hY₀_ordered : Monotone (fun i : Fin n => x₀ i.succ))
    (hYₙ : ε < x₀ (Fin.last n)) :
    ∃ u : ℝ → ℝ, ∃ x : ℝ → State n, ∃ T : ℝ,
      IsAdmissible n β γ u_max A ε x₀ u x T ∧
        ∀ (v : ℝ → ℝ) (y : ℝ → State n) (τ : ℝ),
          IsAdmissible n β γ u_max A ε x₀ v y τ →
            cost n β A u x T ≤ cost n β A v y τ

end WantedExt.Biology.ErlangSIRIsolationWanted
