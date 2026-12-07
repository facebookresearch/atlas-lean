/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStability
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Sensitive–resistant Hahnfeldt model under chemotherapy and anti-angiogenic therapy

Bodzioch, Bajger and Foryś split the tumour of the Hahnfeldt–Panigrahy–Folkman–Hlatky model into
drug-sensitive and drug-resistant volumes `N₁, N₂` with a common vascular carrying capacity `K`:

  `N₁' = -λ₁ N₁ log ((N₁ + N₂) / K) - τ₁ N₁ + τ₂ N₂ - β₁ N₁ u(t)`,
  `N₂' = -λ₂ N₂ log ((N₁ + N₂) / K) + τ₁ N₁ - τ₂ N₂`,
  `K' = -μ K + b (N₁ + N₂) - d (N₁ + N₂) ^ (2 / 3) K - β K u(t) - γ K v(t)`,

with chemotherapeutic dose `u(t)` and anti-angiogenic dose `v(t)`. For constant doses, write
`A = λ₁ τ₁`, `B = λ₂ τ₁ - λ₁ τ₂ + β₁ λ₂ u`, `C = -λ₂ τ₂`, `Δ = B² - 4 A C`,
`R = (√Δ - B) / (2 A)` and `α = (τ₁ R - τ₂) / λ₂`.

## Main definitions

* `Params`: the ten rates and their signs.
* `Params.field`: the right-hand side at doses `u, v`, on states `![N₁, N₂, K]`.
* `Params.quadA`, `Params.quadB`, `Params.quadC`, `Params.disc`, `Params.ratio`,
  `Params.logRatio`: `A`, `B`, `C`, `Δ`, `R` and `α`.
* `Params.margin`, `Params.capacity`, `Params.steadyState`: the existence margin
  `b e^α - μ - β u - γ v`, the steady capacity `K̄` and the steady state `(N̄₁, N̄₂, K̄)`.
* `Params.jacobian`: the Jacobian matrix of the right-hand side.

## Main results

* `Params.pos_of_hasDerivAt`: the open positive orthant is positively invariant for bounded
  nonnegative doses.
* `Params.exists_forall_hasDerivAt`: for continuous nonnegative doses, every positive initial
  state starts a positive solution defined for all `t ≥ 0`.
* `Params.field_eq_zero_iff`, `Params.existsUnique_steadyState_iff`: the positive steady states
  under constant doses; there is exactly one if and only if `b e^α - μ - β u - γ v > 0`.
* `Params.hasFDerivAt_field`, `Params.isHurwitz_jacobian`,
  `Params.charpoly_jacobian_steadyState`: for constant doses `u, v ≥ 0`, the Jacobian at every
  positive steady state is Hurwitz, by the Routh–Hurwitz criterion with an explicit positive
  constant coefficient.
* `Params.steadyState_locallyExponentiallyStable`: for constant doses `u, v ≥ 0`, the steady
  state is locally exponentially stable whenever it exists.
* `Params.steadyState_of_d_lt_margin`: for constant doses `u, v ≥ 0`, the sufficient condition
  `b e^α - μ - β u - γ v > d` for existence and stability.
* `Params.logRatio_eq`, `Params.ratio_antitone`: `α = -β₁ u R / (λ₁ R + λ₂)`, and `R` does not
  increase with the chemotherapeutic dose.

`Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldtCombinedTherapy` collects these results
in one statement.

## Implementation notes

`Real.log` and `Real.rpow` make the right-hand side total; its meaning is on the open positive
orthant, which the solutions of `Params.exists_forall_hasDerivAt` never leave. Invariance is
proved by exponential lower bounds on `[0, T)` (from an upper bound on `N₁ + N₂ + K` via
`log y ≥ 1 - 1 / y`), global existence by
`MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact` on the open
orthant with the same bounds, and local exponential stability by
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`.

At a positive steady state for doses `u, v ≥ 0`, with `N = N₁ + N₂`,
`S = λ₁ τ₁ N₁ / N₂ + λ₂ τ₂ N₂ / N₁` and `b N / K = μ + d N ^ (2 / 3) + β u + γ v`, the
characteristic coefficients are
`a₂ = τ₂ N₂ / N₁ + λ₁ N₁ / N + τ₁ N₁ / N₂ + λ₂ N₂ / N + b N / K`,
`a₁ = S + (b N / K) (τ₁ N₁ / N₂ + τ₂ N₂ / N₁) + (2 / 3) d N ^ (2 / 3) (λ₁ N₁ + λ₂ N₂) / N` and
`a₀ = (2 / 3) d N ^ (2 / 3) S`, so `a₂ a₁ ≥ (b N / K) S ≥ d N ^ (2 / 3) S > a₀`. The source's
Jacobian has `λᵢ Nᵢ / ((N₁ + N₂) K)` in its third column where the derivative is `λᵢ Nᵢ / K`;
with the derivative, existence of the steady state alone gives stability, and the source's
condition (7) is not needed (a derived correction).

## References

* M. Bodzioch, P. Bajger, U. Foryś, "Angiogenesis and chemotherapy resistance: optimizing
  chemotherapy scheduling using mathematical modeling", J. Cancer Res. Clin. Oncol. 147 (2021)
  2281–2299, System (1), Table 1 and Appendix (Propositions 1–5, equations (2)–(8)),
  <https://doi.org/10.1007/s00432-021-03657-9>.
* P. Hahnfeldt, D. Panigrahy, J. Folkman, L. Hlatky, "Tumor development under angiogenic
  signaling: a dynamical theory of tumor growth, treatment response, and postvascular
  dormancy", Cancer Research 59 (1999) 4770–4775.
-/

open Real Set Filter Topology

@[expose] public section

namespace Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt

/-- **Parameters of the sensitive–resistant Hahnfeldt model.** The Gompertz proliferation rates
`λ₁, λ₂ > 0` (fields `lam₁`, `lam₂`) of sensitive and resistant cells, the mutation rates
`τ₁ > 0` (to resistance) and `τ₂ > 0` (back to sensitivity), the endothelial death rate `μ ≥ 0`,
the vascular stimulation and inhibition rates `b > 0` and `d > 0`, the chemotherapeutic kill rate
`β₁ ≥ 0` of sensitive cells, and the vascular sensitivities `β ≥ 0` and `γ ≥ 0` to the
chemotherapeutic and anti-angiogenic doses.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), System (1) and
Table 1. -/
structure Params where
  /-- The Gompertz proliferation rate `λ₁` of sensitive cells. -/
  lam₁ : ℝ
  /-- The Gompertz proliferation rate `λ₂` of resistant cells. -/
  lam₂ : ℝ
  /-- The mutation rate `τ₁` from sensitivity to resistance. -/
  τ₁ : ℝ
  /-- The mutation rate `τ₂` from resistance back to sensitivity. -/
  τ₂ : ℝ
  /-- The natural death rate `μ` of endothelial cells. -/
  μ : ℝ
  /-- The rate `b` at which the tumour stimulates vascular growth. -/
  b : ℝ
  /-- The rate `d` at which the tumour inhibits the vasculature. -/
  d : ℝ
  /-- The chemotherapeutic kill rate `β₁` of sensitive cells. -/
  β₁ : ℝ
  /-- The sensitivity `β` of the vasculature to the chemotherapeutic dose. -/
  β : ℝ
  /-- The sensitivity `γ` of the vasculature to the anti-angiogenic dose. -/
  γ : ℝ
  lam₁_pos : 0 < lam₁
  lam₂_pos : 0 < lam₂
  τ₁_pos : 0 < τ₁
  τ₂_pos : 0 < τ₂
  b_pos : 0 < b
  d_pos : 0 < d
  μ_nonneg : 0 ≤ μ
  β₁_nonneg : 0 ≤ β₁
  β_nonneg : 0 ≤ β
  γ_nonneg : 0 ≤ γ

namespace Params

variable (p : Params)

/-- **Right-hand side of the sensitive–resistant Hahnfeldt model.** At the constant doses `u, v`
and the state `x = (N₁, N₂, K)`, packed as `![N₁, N₂, K]`, the components are
`-λ₁ N₁ log ((N₁ + N₂) / K) - τ₁ N₁ + τ₂ N₂ - β₁ N₁ u`,
`-λ₂ N₂ log ((N₁ + N₂) / K) + τ₁ N₁ - τ₂ N₂` and
`-μ K + b (N₁ + N₂) - d (N₁ + N₂) ^ (2 / 3) K - β K u - γ K v`, with `Real.log` and `Real.rpow`.
A time-dependent dose schedule enters as `p.field (u t) (v t)`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), System (1). -/
noncomputable def field (u v : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-p.lam₁ * x 0 * Real.log ((x 0 + x 1) / x 2) - p.τ₁ * x 0 + p.τ₂ * x 1 - p.β₁ * x 0 * u,
    -p.lam₂ * x 1 * Real.log ((x 0 + x 1) / x 2) + p.τ₁ * x 0 - p.τ₂ * x 1,
    -p.μ * x 2 + p.b * (x 0 + x 1) - p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) * x 2 - p.β * x 2 * u -
      p.γ * x 2 * v]

/-- **Leading coefficient of the steady-state quadratic.** `A = λ₁ τ₁`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (4). -/
def quadA : ℝ := p.lam₁ * p.τ₁

/-- **Linear coefficient of the steady-state quadratic.** `B = λ₂ τ₁ - λ₁ τ₂ + β₁ λ₂ u` at the
chemotherapeutic dose `u`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (4). -/
def quadB (u : ℝ) : ℝ := p.lam₂ * p.τ₁ - p.lam₁ * p.τ₂ + p.β₁ * p.lam₂ * u

/-- **Constant coefficient of the steady-state quadratic.** `C = -λ₂ τ₂`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (4). -/
def quadC : ℝ := -(p.lam₂ * p.τ₂)

/-- **Discriminant of the steady-state quadratic.** `Δ = B² - 4 A C` at the dose `u`, with
`A = Params.quadA`, `B = Params.quadB u` and `C = Params.quadC`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (4). -/
def disc (u : ℝ) : ℝ := p.quadB u ^ 2 - 4 * p.quadA * p.quadC

/-- **Steady-state composition ratio.** `R = (√Δ - B) / (2 A)` at the dose `u`, with
`A = Params.quadA`, `B = Params.quadB u` and `Δ = Params.disc u`; at a positive steady state
`(N₁, N₂, K)` for the doses `u` and any `v`, `R = N₁ / N₂` (`Params.field_eq_zero_iff`).

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (5). -/
noncomputable def ratio (u : ℝ) : ℝ := (√(p.disc u) - p.quadB u) / (2 * p.quadA)

/-- **Steady-state log-density.** `α = (τ₁ R - τ₂) / λ₂` at the dose `u`, with
`R = Params.ratio u`; at a positive steady state `(N₁, N₂, K)` for the doses `u` and any `v`,
`log ((N₁ + N₂) / K) = α` (`Params.field_eq_zero_iff`).

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (4). -/
noncomputable def logRatio (u : ℝ) : ℝ := (p.τ₁ * p.ratio u - p.τ₂) / p.lam₂

/-- **Existence margin of the steady state.** `b e^α - μ - β u - γ v` at the doses `u, v`, with
`α = Params.logRatio u`; a positive steady state exists exactly when it is positive
(`Params.existsUnique_steadyState_iff`).

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), condition (3). -/
noncomputable def margin (u v : ℝ) : ℝ :=
  p.b * Real.exp (p.logRatio u) - p.μ - p.β * u - p.γ * v

/-- **Steady-state carrying capacity.** `K̄ = (b e^α - μ - β u - γ v) ^ (3 / 2) / (d ^ (3 / 2) e^α)`
at the doses `u, v`, with `α = Params.logRatio u` and `Real.rpow`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (2). -/
noncomputable def capacity (u v : ℝ) : ℝ :=
  p.margin u v ^ ((3 : ℝ) / 2) / (p.d ^ ((3 : ℝ) / 2) * Real.exp (p.logRatio u))

/-- **The positive steady state.** `(N̄₁, N̄₂, K̄) = (K̄ e^α R / (1 + R), K̄ e^α / (1 + R), K̄)` at
the doses `u, v`, with `K̄ = Params.capacity u v`, `α = Params.logRatio u` and `R = Params.ratio u`,
so that `N̄₁ = R N̄₂` (`Params.steadyState_zero_eq`) and `N̄₁ + N̄₂ = K̄ e^α`
(`Params.steadyState_add`). The source's equation (2) prints the two tumour coordinates
interchanged; this order is the one its equations (5) and (6) give (a derived correction).

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equations
(2), (5) and (6). -/
noncomputable def steadyState (u v : ℝ) : Fin 3 → ℝ :=
  ![p.capacity u v * Real.exp (p.logRatio u) * p.ratio u / (1 + p.ratio u),
    p.capacity u v * Real.exp (p.logRatio u) / (1 + p.ratio u), p.capacity u v]

/-! ### The steady-state quadratic -/

theorem quadA_pos : 0 < p.quadA := mul_pos p.lam₁_pos p.τ₁_pos

theorem quadC_neg : p.quadC < 0 := neg_neg_of_pos (mul_pos p.lam₂_pos p.τ₂_pos)

/-- **The discriminant exceeds `B²`.** For every dose `u`, `B² < Δ = B² - 4 A C`, with
`A = λ₁ τ₁`, `B = λ₂ τ₁ - λ₁ τ₂ + β₁ λ₂ u` and `C = -λ₂ τ₂`, since `A C < 0`. -/
theorem sq_quadB_lt_disc (u : ℝ) : p.quadB u ^ 2 < p.disc u := by
  have := mul_neg_of_pos_of_neg p.quadA_pos p.quadC_neg
  unfold disc
  linarith

theorem disc_pos (u : ℝ) : 0 < p.disc u := (sq_nonneg _).trans_lt (p.sq_quadB_lt_disc u)

/-- **The composition ratio is positive.** For every dose `u`, `0 < R = (√Δ - B) / (2 A)`, with
`A, B, Δ` of `Params.quadA`, `Params.quadB` and `Params.disc`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), equation (5). -/
theorem ratio_pos (u : ℝ) : 0 < p.ratio u := by
  have hlt : p.quadB u < √(p.disc u) := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) (p.sq_quadB_lt_disc u)
    rw [Real.sqrt_sq_eq_abs] at h
    exact (le_abs_self _).trans_lt h
  exact div_pos (sub_pos.2 hlt) (mul_pos two_pos p.quadA_pos)

/-- **The composition ratio solves the quadratic.** For every dose `u`, `A R² + B R + C = 0`, with
`A, B, C` of `Params.quadA`, `Params.quadB`, `Params.quadC` and `R = Params.ratio u`. -/
theorem quad_ratio (u : ℝ) : p.quadA * p.ratio u ^ 2 + p.quadB u * p.ratio u + p.quadC = 0 := by
  have hA := p.quadA_pos.ne'
  have hs := Real.sq_sqrt (p.disc_pos u).le
  have hd : p.disc u = p.quadB u ^ 2 - 4 * p.quadA * p.quadC := rfl
  unfold ratio
  field_simp
  linear_combination hs + hd

/-- **The positive root of the quadratic.** At the dose `u`, if `s > 0` and
`A s² + B s + C = 0` (with `A, B, C` of `Params.quadA`, `Params.quadB`, `Params.quadC`), then
`s = R = Params.ratio u`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
proof of Proposition 3 (Vieta's formula `x₁ x₂ = -λ₂ τ₂ / (λ₁ τ₁) < 0`). -/
theorem eq_ratio_of_quad {u s : ℝ} (hs : 0 < s)
    (h : p.quadA * s ^ 2 + p.quadB u * s + p.quadC = 0) : s = p.ratio u := by
  have hA := p.quadA_pos
  have hlin : 0 < 2 * p.quadA * s + p.quadB u := by
    have h1 : s * (p.quadA * s + p.quadB u) = -p.quadC := by linear_combination h
    have h2 : 0 < p.quadA * s + p.quadB u := by
      by_contra! hn
      nlinarith [p.quadC_neg, mul_nonpos_of_nonneg_of_nonpos hs.le hn]
    nlinarith [mul_pos hA hs]
  have hsq : (2 * p.quadA * s + p.quadB u) ^ 2 = p.disc u := by
    unfold disc
    linear_combination 4 * p.quadA * h
  have hroot : √(p.disc u) = 2 * p.quadA * s + p.quadB u := by
    rw [← hsq, Real.sqrt_sq hlin.le]
  unfold ratio
  rw [hroot]
  field_simp
  ring

/-- **Closed form of the steady-state log-density.** For every dose `u`,
`α = -β₁ u R / (λ₁ R + λ₂)`, with `α = Params.logRatio u` and `R = Params.ratio u`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
proof of Proposition 3 (adding the tumour equations); derived from equations (4) and (5). -/
theorem logRatio_eq (u : ℝ) :
    p.logRatio u = -(p.β₁ * u * p.ratio u) / (p.lam₁ * p.ratio u + p.lam₂) := by
  have hR := p.ratio_pos u
  have hq := p.quad_ratio u
  have hden : 0 < p.lam₁ * p.ratio u + p.lam₂ := by
    have := mul_pos p.lam₁_pos hR
    linarith [p.lam₂_pos]
  unfold logRatio
  rw [div_eq_div_iff p.lam₂_pos.ne' hden.ne']
  unfold quadA quadB quadC at hq
  linear_combination hq

/-- **Chemotherapy lowers the steady-state log-density.** If the dose satisfies `u ≥ 0`, then
`α = Params.logRatio u ≤ 0`. -/
theorem logRatio_nonpos {u : ℝ} (hu : 0 ≤ u) : p.logRatio u ≤ 0 := by
  rw [p.logRatio_eq]
  have hR := p.ratio_pos u
  have hden : 0 < p.lam₁ * p.ratio u + p.lam₂ := by
    have := mul_pos p.lam₁_pos hR
    linarith [p.lam₂_pos]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (mul_nonneg (mul_nonneg p.β₁_nonneg hu) hR.le)) hden.le

/-! ### Components -/

theorem field_zero (u v : ℝ) (x : Fin 3 → ℝ) :
    p.field u v x 0 = -p.lam₁ * x 0 * Real.log ((x 0 + x 1) / x 2) - p.τ₁ * x 0 + p.τ₂ * x 1 -
      p.β₁ * x 0 * u := rfl

theorem field_one (u v : ℝ) (x : Fin 3 → ℝ) :
    p.field u v x 1 = -p.lam₂ * x 1 * Real.log ((x 0 + x 1) / x 2) + p.τ₁ * x 0 - p.τ₂ * x 1 :=
  rfl

theorem field_two (u v : ℝ) (x : Fin 3 → ℝ) :
    p.field u v x 2 = -p.μ * x 2 + p.b * (x 0 + x 1) - p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) * x 2 -
      p.β * x 2 * u - p.γ * x 2 * v := rfl

theorem steadyState_zero (u v : ℝ) :
    p.steadyState u v 0 =
      p.capacity u v * Real.exp (p.logRatio u) * p.ratio u / (1 + p.ratio u) := rfl

theorem steadyState_one (u v : ℝ) :
    p.steadyState u v 1 = p.capacity u v * Real.exp (p.logRatio u) / (1 + p.ratio u) := rfl

theorem steadyState_two (u v : ℝ) : p.steadyState u v 2 = p.capacity u v := rfl

/-! ### The positive steady state -/

/-- **The steady-state capacity is positive.** At the doses `u, v`, if
`b e^α - μ - β u - γ v > 0` (with `α = Params.logRatio u`), then `K̄ = Params.capacity u v > 0`. -/
theorem capacity_pos {u v : ℝ} (h : 0 < p.margin u v) : 0 < p.capacity u v :=
  div_pos (Real.rpow_pos_of_pos h _)
    (mul_pos (Real.rpow_pos_of_pos p.d_pos _) (Real.exp_pos _))

/-- **The steady state is positive.** At the doses `u, v`, if `b e^α - μ - β u - γ v > 0` (with
`α = Params.logRatio u`), then every coordinate `i` of the steady state `(N̄₁, N̄₂, K̄)` of
`Params.steadyState` is positive. -/
theorem steadyState_pos {u v : ℝ} (h : 0 < p.margin u v) (i : Fin 3) :
    0 < p.steadyState u v i := by
  have hK := p.capacity_pos h
  have hR := p.ratio_pos u
  have he := Real.exp_pos (p.logRatio u)
  fin_cases i
  · exact div_pos (mul_pos (mul_pos hK he) hR) (by linarith)
  · exact div_pos (mul_pos hK he) (by linarith)
  · exact hK

/-- **Composition of the steady state.** At the doses `u, v`, the steady state `(N̄₁, N̄₂, K̄)` of
`Params.steadyState` satisfies `N̄₁ = R N̄₂` with `R = Params.ratio u`. -/
theorem steadyState_zero_eq (u v : ℝ) :
    p.steadyState u v 0 = p.ratio u * p.steadyState u v 1 := by
  rw [steadyState_zero, steadyState_one]
  ring

/-- **Size of the steady-state tumour.** At the doses `u, v`, the steady state `(N̄₁, N̄₂, K̄)` of
`Params.steadyState` satisfies `N̄₁ + N̄₂ = K̄ e^α` with `K̄ = Params.capacity u v` and
`α = Params.logRatio u`. -/
theorem steadyState_add (u v : ℝ) :
    p.steadyState u v 0 + p.steadyState u v 1 = p.capacity u v * Real.exp (p.logRatio u) := by
  have hR := p.ratio_pos u
  rw [steadyState_zero, steadyState_one]
  field_simp
  ring

-- With a positive margin `m = b e^α - μ - β u - γ v`, `K̄ e^α = (m / d) ^ (3 / 2)`.
private theorem capacity_mul_exp {u v : ℝ} (h : 0 < p.margin u v) :
    p.capacity u v * Real.exp (p.logRatio u) = (p.margin u v / p.d) ^ ((3 : ℝ) / 2) := by
  rw [capacity, Real.div_rpow h.le p.d_pos.le]
  have he := (Real.exp_pos (p.logRatio u)).ne'
  field_simp

private theorem rpow_three_halves_two_thirds {y : ℝ} (hy : 0 ≤ y) :
    (y ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = y := by
  rw [← Real.rpow_mul hy]
  norm_num

-- The steady-state relation of the sensitive equation: `-λ₁ R α - τ₁ R + τ₂ - β₁ R u = 0`.
private theorem sensitive_relation (u : ℝ) :
    -p.lam₁ * p.ratio u * p.logRatio u - p.τ₁ * p.ratio u + p.τ₂ - p.β₁ * p.ratio u * u = 0 := by
  have hq := p.quad_ratio u
  have hl := p.lam₂_pos.ne'
  unfold quadA quadB quadC at hq
  unfold logRatio
  field_simp
  linear_combination -hq

-- The steady-state relation of the resistant equation: `λ₂ α = τ₁ R - τ₂`.
private theorem resistant_relation (u : ℝ) :
    p.lam₂ * p.logRatio u = p.τ₁ * p.ratio u - p.τ₂ := by
  unfold logRatio
  field_simp [p.lam₂_pos.ne']

/-- **Steady states of the sensitive–resistant Hahnfeldt model.** Fix constant doses `u, v` (of any
sign) and a state `x` with `N₁, N₂, K > 0`. Then `x` is a steady state, `f(u, v, x) = 0`,
(`f = Params.field`) if and only if the margin `b e^α - μ - β u - γ v` is positive and `x` is the
steady state `(K̄ e^α R / (1 + R), K̄ e^α / (1 + R), K̄)` of `Params.steadyState`, with
`K̄ = (b e^α - μ - β u - γ v) ^ (3 / 2) / (d ^ (3 / 2) e^α)`, `R = (√Δ - B) / (2 A)`,
`α = (τ₁ R - τ₂) / λ₂`, `A = λ₁ τ₁`, `B = λ₂ τ₁ - λ₁ τ₂ + β₁ λ₂ u`, `C = -λ₂ τ₂` and
`Δ = B² - 4 A C`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 3 (equations (2)–(6)); the order of `N̄₁, N̄₂` follows equations (5) and (6). -/
theorem field_eq_zero_iff {u v : ℝ} {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) :
    p.field u v x = 0 ↔ 0 < p.margin u v ∧ x = p.steadyState u v := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  constructor
  · intro h
    have e0 : p.field u v x 0 = 0 := congrFun h 0
    have e1 : p.field u v x 1 = 0 := congrFun h 1
    have e2 : p.field u v x 2 = 0 := congrFun h 2
    rw [field_zero] at e0
    rw [field_one] at e1
    rw [field_two] at e2
    set L := Real.log ((x 0 + x 1) / x 2) with hLdef
    have hq : p.quadA * x 0 ^ 2 + p.quadB u * x 0 * x 1 + p.quadC * x 1 ^ 2 = 0 := by
      unfold quadA quadB quadC
      linear_combination (-(p.lam₂ * x 1)) * e0 + (p.lam₁ * x 0) * e1
    have hs : p.quadA * (x 0 / x 1) ^ 2 + p.quadB u * (x 0 / x 1) + p.quadC = 0 := by
      field_simp
      linear_combination hq
    have hR : x 0 / x 1 = p.ratio u := p.eq_ratio_of_quad (div_pos h0 h1) hs
    have hL : L = p.logRatio u := by
      unfold logRatio
      rw [← hR]
      field_simp [p.lam₂_pos.ne']
      linear_combination -e1
    have hN : x 0 + x 1 = x 2 * Real.exp (p.logRatio u) := by
      have he := Real.exp_log (div_pos (add_pos h0 h1) h2)
      rw [← hLdef, hL] at he
      field_simp at he
      linarith
    have hP : 0 < (x 0 + x 1) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (add_pos h0 h1) _
    have hm : p.margin u v = p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) := by
      have hk : x 2 * (p.margin u v - p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3)) = 0 := by
        unfold margin
        linear_combination e2 - p.b * hN
      rcases mul_eq_zero.1 hk with hk | hk
      · exact absurd hk h2.ne'
      · linarith
    have hmpos : 0 < p.margin u v := by rw [hm]; exact mul_pos p.d_pos hP
    refine ⟨hmpos, ?_⟩
    have hNval : x 0 + x 1 = (p.margin u v / p.d) ^ ((3 : ℝ) / 2) := by
      have hPm : (x 0 + x 1) ^ ((2 : ℝ) / 3) = p.margin u v / p.d := by
        rw [hm]; field_simp [p.d_pos.ne']
      rw [← hPm, ← Real.rpow_mul (add_pos h0 h1).le]
      norm_num
    have hK : x 2 = p.capacity u v := by
      have he := (Real.exp_pos (p.logRatio u)).ne'
      have := p.capacity_mul_exp hmpos
      rw [← hNval, hN] at this
      exact mul_right_cancel₀ he this.symm
    have hRpos := p.ratio_pos u
    have hx0 : x 0 = p.ratio u * x 1 := by
      rw [← hR]; field_simp
    funext i
    fin_cases i
    · change x 0 = p.steadyState u v 0
      rw [steadyState_zero, ← hK]
      field_simp
      linear_combination hx0 + p.ratio u * hN
    · change x 1 = p.steadyState u v 1
      rw [steadyState_one, ← hK]
      field_simp
      linear_combination hN - hx0
    · exact hK
  · rintro ⟨hm, rfl⟩
    have hsum := p.steadyState_add u v
    have hK := p.capacity_pos hm
    have he := Real.exp_pos (p.logRatio u)
    have hlog : Real.log ((p.steadyState u v 0 + p.steadyState u v 1) / p.steadyState u v 2) =
        p.logRatio u := by
      rw [hsum, steadyState_two, mul_div_cancel_left₀ _ hK.ne', Real.log_exp]
    have hP : (p.steadyState u v 0 + p.steadyState u v 1) ^ ((2 : ℝ) / 3) =
        p.margin u v / p.d := by
      rw [hsum, p.capacity_mul_exp hm, rpow_three_halves_two_thirds (div_pos hm p.d_pos).le]
    have hs := p.sensitive_relation u
    have hr := p.resistant_relation u
    have hz := p.steadyState_zero_eq u v
    funext i
    fin_cases i
    · change p.field u v (p.steadyState u v) 0 = 0
      rw [field_zero, hlog, hz]
      linear_combination p.steadyState u v 1 * hs
    · change p.field u v (p.steadyState u v) 1 = 0
      rw [field_one, hlog, hz]
      linear_combination (-p.steadyState u v 1) * hr
    · change p.field u v (p.steadyState u v) 2 = 0
      rw [field_two, hP, hsum, steadyState_two]
      unfold margin
      field_simp [p.d_pos.ne']
      ring

/-- **Existence and uniqueness of the positive steady state.** For constant doses `u, v` (of any
sign), the sensitive–resistant Hahnfeldt model has exactly one steady state with `N₁, N₂, K > 0`
if and only if `b e^α - μ - β u - γ v > 0`, with `α = Params.logRatio u`; otherwise it has none
(`Params.field_eq_zero_iff`).

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 3 and condition (3). -/
theorem existsUnique_steadyState_iff (u v : ℝ) :
    (∃! x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ p.field u v x = 0) ↔ 0 < p.margin u v := by
  constructor
  · rintro ⟨x, ⟨hx, hf⟩, -⟩
    exact ((p.field_eq_zero_iff hx).1 hf).1
  · intro hm
    refine ⟨p.steadyState u v, ⟨p.steadyState_pos hm, ?_⟩, ?_⟩
    · exact (p.field_eq_zero_iff (p.steadyState_pos hm)).2 ⟨hm, rfl⟩
    · rintro y ⟨hy, hf⟩
      exact ((p.field_eq_zero_iff hy).1 hf).2

/-! ### Positive invariance and global existence -/

-- A scalar comparison: if `f' = df/dt` and `k f ≤ f'` on `[0, T)`, then `f 0 e^{k t} ≤ f t`
-- there.
private theorem mul_exp_le_of_hasDerivAt {f f' : ℝ → ℝ} {k T : ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt f (f' t) t) (hk : ∀ t ∈ Ico 0 T, k * f t ≤ f' t) :
    ∀ t ∈ Ico 0 T, f 0 * Real.exp (k * t) ≤ f t := by
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hgd : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => f s * Real.exp (-(k * s)))
      ((f' s - k * f s) * Real.exp (-(k * s))) s := by
    intro s hs
    have h2 : HasDerivAt (fun s => Real.exp (-(k * s))) (Real.exp (-(k * s)) * (-(k * 1))) s :=
      ((hasDerivAt_id' s).const_mul k).neg.exp
    convert (hd s (hsub hs)).mul h2 using 1
    ring
  have hmono : MonotoneOn (fun s => f s * Real.exp (-(k * s))) (Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs => (hgd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hgd s (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
    have := hk s (hsub (interior_subset hs))
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hle := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have he : Real.exp (-(k * t)) * Real.exp (k * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc f 0 * Real.exp (k * t) ≤ f t * Real.exp (-(k * t)) * Real.exp (k * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = f t := by rw [mul_assoc, he, mul_one]

-- A scalar comparison: if `f' = df/dt` and `f' ≤ k f` on `[0, T)`, then `f t ≤ f 0 e^{k t}`
-- there.
private theorem le_mul_exp_of_hasDerivAt {f f' : ℝ → ℝ} {k T : ℝ}
    (hd : ∀ t ∈ Ico 0 T, HasDerivAt f (f' t) t) (hk : ∀ t ∈ Ico 0 T, f' t ≤ k * f t) :
    ∀ t ∈ Ico 0 T, f t ≤ f 0 * Real.exp (k * t) := by
  intro t ht
  have := mul_exp_le_of_hasDerivAt (f := fun s => -f s) (f' := fun s => -f' s) (k := k)
    (fun s hs => (hd s hs).neg) (fun s hs => by have := hk s hs; linarith) t ht
  linarith

-- On positive states and nonnegative doses, the total `N₁ + N₂ + K` grows at rate at most
-- `λ₁ + λ₂ + b`, by `log y ≥ 1 - 1 / y`.
private theorem field_sum_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {y : Fin 3 → ℝ}
    (hy : ∀ i, 0 < y i) :
    p.field u v y 0 + p.field u v y 1 + p.field u v y 2 ≤
      (p.lam₁ + p.lam₂ + p.b) * (y 0 + y 1 + y 2) := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hN : 0 < y 0 + y 1 := add_pos h0 h1
  rw [field_zero, field_one, field_two]
  set L := Real.log ((y 0 + y 1) / y 2)
  have hL : 1 - y 2 / (y 0 + y 1) ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hN h2)
    rwa [inv_div] at this
  have ha : 0 ≤ p.lam₁ * y 0 + p.lam₂ * y 1 :=
    add_nonneg (mul_pos p.lam₁_pos h0).le (mul_pos p.lam₂_pos h1).le
  have hA : (p.lam₁ * y 0 + p.lam₂ * y 1) * (1 - y 2 / (y 0 + y 1)) ≤
      (p.lam₁ * y 0 + p.lam₂ * y 1) * L := mul_le_mul_of_nonneg_left hL ha
  have hB : (p.lam₁ * y 0 + p.lam₂ * y 1) * (y 2 / (y 0 + y 1)) ≤ (p.lam₁ + p.lam₂) * y 2 := by
    rw [mul_div_assoc', div_le_iff₀ hN]
    nlinarith [mul_pos (mul_pos p.lam₁_pos h1) h2, mul_pos (mul_pos p.lam₂_pos h0) h2]
  have hP : 0 ≤ p.d * (y 0 + y 1) ^ ((2 : ℝ) / 3) * y 2 :=
    (mul_pos (mul_pos p.d_pos (Real.rpow_pos_of_pos hN _)) h2).le
  have hβ₁ : 0 ≤ p.β₁ * y 0 * u := mul_nonneg (mul_nonneg p.β₁_nonneg h0.le) hu
  have hβ : 0 ≤ p.β * y 2 * u := mul_nonneg (mul_nonneg p.β_nonneg h2.le) hu
  have hγ : 0 ≤ p.γ * y 2 * v := mul_nonneg (mul_nonneg p.γ_nonneg h2.le) hv
  have hμ : 0 ≤ p.μ * y 2 := mul_nonneg p.μ_nonneg h2.le
  have hb2 : 0 ≤ p.b * y 2 := mul_nonneg p.b_pos.le h2.le
  have hl : 0 ≤ (p.lam₁ + p.lam₂) * (y 0 + y 1) :=
    mul_nonneg (add_pos p.lam₁_pos p.lam₂_pos).le hN.le
  linarith

-- On positive states with `N₁ + N₂ ≤ M` and doses `u ≤ U`, `v ≤ V`, the capacity decays at rate
-- at most `μ + d M^{2/3} + β U + γ V`.
private theorem field_two_ge {u v U V M : ℝ} (huU : u ≤ U) (hvV : v ≤ V) {y : Fin 3 → ℝ}
    (hy : ∀ i, 0 < y i) (hM : y 0 + y 1 ≤ M) :
    -(p.μ + p.d * M ^ ((2 : ℝ) / 3) + p.β * U + p.γ * V) * y 2 ≤ p.field u v y 2 := by
  have h2 := hy 2
  have hN : 0 < y 0 + y 1 := add_pos (hy 0) (hy 1)
  rw [field_two]
  have hP : (y 0 + y 1) ^ ((2 : ℝ) / 3) ≤ M ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hN.le hM (by norm_num)
  have e1 : p.d * (y 0 + y 1) ^ ((2 : ℝ) / 3) * y 2 ≤ p.d * M ^ ((2 : ℝ) / 3) * y 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP p.d_pos.le) h2.le
  have e2 : p.β * y 2 * u ≤ p.β * y 2 * U :=
    mul_le_mul_of_nonneg_left huU (mul_nonneg p.β_nonneg h2.le)
  have e3 : p.γ * y 2 * v ≤ p.γ * y 2 * V :=
    mul_le_mul_of_nonneg_left hvV (mul_nonneg p.γ_nonneg h2.le)
  have e4 : 0 ≤ p.b * (y 0 + y 1) := mul_nonneg p.b_pos.le hN.le
  nlinarith

-- On positive states with `N₁ + N₂ ≤ M`, `K ≥ m > 0` and dose `u ≤ U`, the sensitive volume
-- decays at rate at most `λ₁ |log (M / m)| + τ₁ + β₁ U`.
private theorem field_zero_ge {u v U M m : ℝ} (huU : u ≤ U) {y : Fin 3 → ℝ}
    (hy : ∀ i, 0 < y i) (hM : y 0 + y 1 ≤ M) (hm : 0 < m) (hmK : m ≤ y 2) :
    -(p.lam₁ * |Real.log (M / m)| + p.τ₁ + p.β₁ * U) * y 0 ≤ p.field u v y 0 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hN : 0 < y 0 + y 1 := add_pos h0 h1
  rw [field_zero]
  have hL : Real.log ((y 0 + y 1) / y 2) ≤ |Real.log (M / m)| :=
    (Real.log_le_log (div_pos hN h2) (div_le_div₀ (hN.le.trans hM) hM hm hmK)).trans
      (le_abs_self _)
  have e1 : p.lam₁ * y 0 * Real.log ((y 0 + y 1) / y 2) ≤ p.lam₁ * y 0 * |Real.log (M / m)| :=
    mul_le_mul_of_nonneg_left hL (mul_pos p.lam₁_pos h0).le
  have e2 : p.β₁ * y 0 * u ≤ p.β₁ * y 0 * U :=
    mul_le_mul_of_nonneg_left huU (mul_nonneg p.β₁_nonneg h0.le)
  have e3 : 0 ≤ p.τ₂ * y 1 := mul_nonneg p.τ₂_pos.le h1.le
  nlinarith

-- On positive states with `N₁ + N₂ ≤ M` and `K ≥ m > 0`, the resistant volume decays at rate at
-- most `λ₂ |log (M / m)| + τ₂`.
private theorem field_one_ge {u v M m : ℝ} {y : Fin 3 → ℝ} (hy : ∀ i, 0 < y i)
    (hM : y 0 + y 1 ≤ M) (hm : 0 < m) (hmK : m ≤ y 2) :
    -(p.lam₂ * |Real.log (M / m)| + p.τ₂) * y 1 ≤ p.field u v y 1 := by
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hN : 0 < y 0 + y 1 := add_pos h0 h1
  rw [field_one]
  have hL : Real.log ((y 0 + y 1) / y 2) ≤ |Real.log (M / m)| :=
    (Real.log_le_log (div_pos hN h2) (div_le_div₀ (hN.le.trans hM) hM hm hmK)).trans
      (le_abs_self _)
  have e1 : p.lam₂ * y 1 * Real.log ((y 0 + y 1) / y 2) ≤ p.lam₂ * y 1 * |Real.log (M / m)| :=
    mul_le_mul_of_nonneg_left hL (mul_pos p.lam₂_pos h1).le
  have e3 : 0 ≤ p.τ₁ * y 0 := mul_nonneg p.τ₁_pos.le h0.le
  nlinarith

-- A priori bounds: a positive solution on `[0, T)` with doses `0 ≤ u ≤ U`, `0 ≤ v ≤ V` stays in a
-- box `[m, M]³` with `m > 0`.
private theorem exists_bounds {u v : ℝ → ℝ} {x : ℝ → Fin 3 → ℝ} {T U V : ℝ}
    (hu : ∀ t ∈ Ico 0 T, 0 ≤ u t ∧ u t ≤ U) (hv : ∀ t ∈ Ico 0 T, 0 ≤ v t ∧ v t ≤ V)
    (hx : ∀ t ∈ Ico 0 T, HasDerivAt x (p.field (u t) (v t) (x t)) t)
    (hpos : ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i) :
    ∃ m M : ℝ, 0 < m ∧ ∀ t ∈ Ico 0 T, ∀ i, m ≤ x t i ∧ x t i ≤ M := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨1, 0, one_pos, fun t ht => absurd (ht.1.trans_lt ht.2) (not_lt.2 hT)⟩
  have h00 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hd : ∀ t ∈ Ico 0 T, ∀ i, HasDerivAt (fun s => x s i) (p.field (u t) (v t) (x t) i) t :=
    fun t ht i => hasDerivAt_pi.1 (hx t ht) i
  have hc : 0 < p.lam₁ + p.lam₂ + p.b := by linarith [p.lam₁_pos, p.lam₂_pos, p.b_pos]
  -- the total stays below `M`
  have hS := le_mul_exp_of_hasDerivAt (f := fun s => x s 0 + x s 1 + x s 2)
    (k := p.lam₁ + p.lam₂ + p.b)
    (fun t ht => ((hd t ht 0).add (hd t ht 1)).add (hd t ht 2))
    (fun t ht => p.field_sum_le (hu t ht).1 (hv t ht).1 (hpos t ht))
  set M := (x 0 0 + x 0 1 + x 0 2) * Real.exp ((p.lam₁ + p.lam₂ + p.b) * T) with hMdef
  have hS0 : 0 < x 0 0 + x 0 1 + x 0 2 := by
    have := hpos 0 h00; linarith [this 0, this 1, this 2]
  have hSM : ∀ t ∈ Ico 0 T, x t 0 + x t 1 + x t 2 ≤ M := by
    intro t ht
    refine (hS t ht).trans (mul_le_mul_of_nonneg_left ?_ hS0.le)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2.le hc.le)
  have hNM : ∀ t ∈ Ico 0 T, x t 0 + x t 1 ≤ M := fun t ht => by
    linarith [hSM t ht, hpos t ht 2]
  -- the capacity stays above `mK`
  obtain ⟨hU0, -⟩ := hu 0 h00
  obtain ⟨hV0, -⟩ := hv 0 h00
  set kK := p.μ + p.d * M ^ ((2 : ℝ) / 3) + p.β * U + p.γ * V with hkK
  have hU : 0 ≤ U := hU0.trans (hu 0 h00).2
  have hV : 0 ≤ V := hV0.trans (hv 0 h00).2
  have hkK0 : 0 ≤ kK := by
    have : 0 ≤ p.d * M ^ ((2 : ℝ) / 3) :=
      mul_nonneg p.d_pos.le (Real.rpow_nonneg (hS0.le.trans (hSM 0 h00) |>.trans' le_rfl) _)
    have := mul_nonneg p.β_nonneg hU
    have := mul_nonneg p.γ_nonneg hV
    linarith [p.μ_nonneg]
  have hK := mul_exp_le_of_hasDerivAt (f := fun s => x s 2) (k := -kK) (fun t ht => hd t ht 2)
    (fun t ht => p.field_two_ge (hu t ht).2 (hv t ht).2 (hpos t ht) (hNM t ht))
  set mK := x 0 2 * Real.exp (-kK * T) with hmK
  have hmK0 : 0 < mK := mul_pos (hpos 0 h00 2) (Real.exp_pos _)
  have hKm : ∀ t ∈ Ico 0 T, mK ≤ x t 2 := by
    intro t ht
    refine le_trans ?_ (hK t ht)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hpos 0 h00 2).le
    nlinarith [ht.2]
  -- the two tumour volumes stay above their own bounds
  set ℓ := |Real.log (M / mK)|
  have h0 := mul_exp_le_of_hasDerivAt (f := fun s => x s 0)
    (k := -(p.lam₁ * ℓ + p.τ₁ + p.β₁ * U)) (fun t ht => hd t ht 0)
    (fun t ht => p.field_zero_ge (hu t ht).2 (hpos t ht) (hNM t ht) hmK0 (hKm t ht))
  have h1 := mul_exp_le_of_hasDerivAt (f := fun s => x s 1)
    (k := -(p.lam₂ * ℓ + p.τ₂)) (fun t ht => hd t ht 1)
    (fun t ht => p.field_one_ge (hpos t ht) (hNM t ht) hmK0 (hKm t ht))
  have hk0 : 0 ≤ p.lam₁ * ℓ + p.τ₁ + p.β₁ * U := by
    have := mul_nonneg p.lam₁_pos.le (abs_nonneg (Real.log (M / mK)))
    have := mul_nonneg p.β₁_nonneg hU
    linarith [p.τ₁_pos]
  have hk1 : 0 ≤ p.lam₂ * ℓ + p.τ₂ := by
    have := mul_nonneg p.lam₂_pos.le (abs_nonneg (Real.log (M / mK)))
    linarith [p.τ₂_pos]
  set m₀ := x 0 0 * Real.exp (-(p.lam₁ * ℓ + p.τ₁ + p.β₁ * U) * T)
  set m₁ := x 0 1 * Real.exp (-(p.lam₂ * ℓ + p.τ₂) * T)
  have hm₀ : 0 < m₀ := mul_pos (hpos 0 h00 0) (Real.exp_pos _)
  have hm₁ : 0 < m₁ := mul_pos (hpos 0 h00 1) (Real.exp_pos _)
  have hx0 : ∀ t ∈ Ico 0 T, m₀ ≤ x t 0 := by
    intro t ht
    refine le_trans ?_ (h0 t ht)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hpos 0 h00 0).le
    nlinarith [ht.2]
  have hx1 : ∀ t ∈ Ico 0 T, m₁ ≤ x t 1 := by
    intro t ht
    refine le_trans ?_ (h1 t ht)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hpos 0 h00 1).le
    nlinarith [ht.2]
  refine ⟨min (min m₀ m₁) mK, M, lt_min (lt_min hm₀ hm₁) hmK0, fun t ht i => ?_⟩
  have hp := hpos t ht
  have hS' := hSM t ht
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  fin_cases i
  · change _ ≤ x t 0 ∧ x t 0 ≤ M
    exact ⟨(min_le_left _ _).trans ((min_le_left _ _).trans (hx0 t ht)), by linarith⟩
  · change _ ≤ x t 1 ∧ x t 1 ≤ M
    exact ⟨(min_le_left _ _).trans ((min_le_right _ _).trans (hx1 t ht)), by linarith⟩
  · change _ ≤ x t 2 ∧ x t 2 ≤ M
    exact ⟨(min_le_right _ _).trans (hKm t ht), by linarith⟩

/-- **Positive invariance of the open orthant.** Let `T` be a time, let the doses `u, v` satisfy
`0 ≤ u(t) ≤ U` and `0 ≤ v(t) ≤ V` for `0 ≤ t < T`, and let `x` solve
`x'(t) = f(u(t), v(t), x(t))` at every `0 ≤ t < T`, with `N₁(0), N₂(0), K(0) > 0`. Then
`N₁(t), N₂(t), K(t) > 0` for every `0 ≤ t < T`. The doses need not be continuous.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 1; here proved by exponential lower bounds rather than the source's boundary-sign
argument. Here `f = Params.field`. -/
theorem pos_of_hasDerivAt {u v : ℝ → ℝ} {x : ℝ → Fin 3 → ℝ} {T U V : ℝ}
    (hu : ∀ t ∈ Ico 0 T, 0 ≤ u t ∧ u t ≤ U) (hv : ∀ t ∈ Ico 0 T, 0 ≤ v t ∧ v t ≤ V)
    (hx : ∀ t ∈ Ico 0 T, HasDerivAt x (p.field (u t) (v t) (x t)) t) (h0 : ∀ i, 0 < x 0 i) :
    ∀ t ∈ Ico 0 T, ∀ i, 0 < x t i := by
  intro t ht
  by_contra hneg
  push Not at hneg
  have hcl : IsClosed {y : Fin 3 → ℝ | ∃ i, y i ≤ 0} := by
    have : {y : Fin 3 → ℝ | ∃ i, y i ≤ 0} = ⋃ i, {y : Fin 3 → ℝ | y i ≤ 0} := by
      ext y; simp
    rw [this]
    exact isClosed_iUnion_of_finite fun i => isClosed_le (continuous_apply i) continuous_const
  have hcont : ContinuousOn x (Icc 0 t) := fun s hs =>
    (hx s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
  set B := Icc 0 t ∩ x ⁻¹' {y : Fin 3 → ℝ | ∃ i, y i ≤ 0} with hB
  have hBc : IsClosed B := hcont.preimage_isClosed_of_isClosed isClosed_Icc hcl
  have hBne : B.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hneg⟩
  have hBb : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
  have hs₀ : sInf B ∈ B := hBc.csInf_mem hBne hBb
  have hs₀T : sInf B < T := hs₀.1.2.trans_lt ht.2
  have hs₀pos : 0 < sInf B := by
    rcases (hs₀.1.1).lt_or_eq with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hs₀.2
      rw [← h] at hi
      exact absurd hi (not_le.2 (h0 i))
  have hbefore : ∀ r ∈ Ico 0 (sInf B), ∀ i, 0 < x r i := by
    intro r hr i
    by_contra hri
    push Not at hri
    have hrB : r ∈ B := ⟨⟨hr.1, hr.2.le.trans hs₀.1.2⟩, ⟨i, hri⟩⟩
    exact absurd (csInf_le hBb hrB) (not_le.2 hr.2)
  obtain ⟨m, M, hm, hb⟩ := p.exists_bounds (T := sInf B)
    (fun r hr => hu r ⟨hr.1, hr.2.trans hs₀T⟩) (fun r hr => hv r ⟨hr.1, hr.2.trans hs₀T⟩)
    (fun r hr => hx r ⟨hr.1, hr.2.trans hs₀T⟩) hbefore
  obtain ⟨i, hi⟩ := hs₀.2
  have hc : ContinuousAt (fun r => x r i) (sInf B) :=
    continuousAt_pi.1 (hx (sInf B) ⟨hs₀.1.1, hs₀T⟩).continuousAt i
  have hev : ∀ᶠ r in 𝓝[<] (sInf B), m ≤ x r i := by
    filter_upwards [Ioo_mem_nhdsLT hs₀pos] with r hr
    exact (hb r ⟨hr.1.le, hr.2⟩ i).1
  have hlim : m ≤ x (sInf B) i := ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev
  exact absurd hi (not_le.2 (hm.trans_le hlim))

-- The field is `C¹` in the doses and the state jointly at every point of `ℝ × ℝ × (0, ∞)³`.
private theorem contDiffAt_field {q : ℝ × ℝ × (Fin 3 → ℝ)} (hq : ∀ i, 0 < q.2.2 i) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => p.field q.1 q.2.1 q.2.2) q := by
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have hc : ∀ i : Fin 3, ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.2 i) q := by
    intro i
    have : ContDiff ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.2 i) := by fun_prop
    exact this.contDiffAt
  have hu : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.1) q := by
    have : ContDiff ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.1) := by fun_prop
    exact this.contDiffAt
  have hv : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.1) q := by
    have : ContDiff ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.1) := by fun_prop
    exact this.contDiffAt
  have hN : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × (Fin 3 → ℝ) => q.2.2 0 + q.2.2 1) q :=
    (hc 0).add (hc 1)
  have hL : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ × (Fin 3 → ℝ) => Real.log ((q.2.2 0 + q.2.2 1) / q.2.2 2)) q :=
    (hN.div (hc 2) h2.ne').log (div_pos (add_pos h0 h1) h2).ne'
  have hP : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ × (Fin 3 → ℝ) => (q.2.2 0 + q.2.2 1) ^ ((2 : ℝ) / 3)) q :=
    hN.rpow_const_of_ne (add_pos h0 h1).ne'
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact ((((contDiffAt_const.mul (hc 0)).mul hL).sub (contDiffAt_const.mul (hc 0))).add
      (contDiffAt_const.mul (hc 1))).sub ((contDiffAt_const.mul (hc 0)).mul hu)
  · exact (((contDiffAt_const.mul (hc 1)).mul hL).add (contDiffAt_const.mul (hc 0))).sub
      (contDiffAt_const.mul (hc 1))
  · exact (((((contDiffAt_const.mul (hc 2)).add (contDiffAt_const.mul hN)).sub
      ((contDiffAt_const.mul hP).mul (hc 2))).sub ((contDiffAt_const.mul (hc 2)).mul hu)).sub
      ((contDiffAt_const.mul (hc 2)).mul hv))

/-- **Global existence of positive solutions.** Let the doses `u, v` be continuous on `ℝ` and
nonnegative on `[0, ∞)`, and let `N₁(0), N₂(0), K(0) > 0`. Then there is a solution `x` of
`x'(t) = f(u(t), v(t), x(t))` (`f = Params.field`) with `x(0) = (N₁(0), N₂(0), K(0))`,
differentiable at every `t ≥ 0`, whose coordinates stay positive for all `t ≥ 0`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 2 (local existence from the regularity of the right-hand side, global existence
from the bound `N₁ + N₂ + K ≤ O e^{c t}`); the source assumes bounded doses, which continuity
makes unnecessary on each bounded time interval. -/
theorem exists_forall_hasDerivAt {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu₀ : ∀ t, 0 ≤ t → 0 ≤ u t) (hv₀ : ∀ t, 0 ≤ t → 0 ≤ v t) {x₀ : Fin 3 → ℝ}
    (hx₀ : ∀ i, 0 < x₀ i) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧
      ∀ t, 0 ≤ t → HasDerivAt x (p.field (u t) (v t) (x t)) t ∧ ∀ i, 0 < x t i := by
  set D : Set (ℝ × (Fin 3 → ℝ)) := {q | ∀ i, 0 < q.2 i} with hD
  have hDo : IsOpen D := by
    have : D = ⋂ i, {q : ℝ × (Fin 3 → ℝ) | 0 < q.2 i} := by ext q; simp [hD]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)
  set F : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun q => p.field (u q.1) (v q.1) q.2 with hF
  set g : ℝ × (Fin 3 → ℝ) → ℝ × ℝ × (Fin 3 → ℝ) := fun q => (u q.1, v q.1, q.2) with hg
  have hgc : Continuous g :=
    (hu.comp continuous_fst).prodMk ((hv.comp continuous_fst).prodMk continuous_snd)
  have hFc : ContinuousOn F D := fun q hq =>
    ((p.contDiffAt_field (q := g q) hq).continuousAt.comp hgc.continuousAt).continuousWithinAt
  have hlip : ∀ q ∈ D, ∃ C : NNReal, ∃ s ∈ 𝓝 q, ∀ t : ℝ, ∀ y z : Fin 3 → ℝ,
      (t, y) ∈ s ∩ D → (t, z) ∈ s ∩ D → dist (F (t, y)) (F (t, z)) ≤ C * dist y z := by
    intro q hq
    obtain ⟨K, s, hs, hK⟩ := (p.contDiffAt_field (q := g q) hq).exists_lipschitzOnWith
    refine ⟨K, g ⁻¹' s, hgc.continuousAt.preimage_mem_nhds hs, fun t y z hy hz => ?_⟩
    have := hK.dist_le_mul _ hy.1 _ hz.1
    simpa [hg, Prod.dist_eq] using this
  obtain ⟨I, x, hx0, hIo, h0I, hIc, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact D F 0 x₀
      hDo hx₀ hFc hlip
  have hglobal : Ici 0 ⊆ I := by
    intro t₁ ht₁
    by_contra hnot
    -- `I ∩ [0, ∞)` is `[0, T)` for some finite `T`
    have hbdd : BddAbove (I ∩ Ici 0) := ⟨t₁, fun s hs => by
      by_contra hst
      exact hnot (hIc 0 h0I s hs.1 ⟨ht₁, (not_le.1 hst).le⟩)⟩
    have hne : (I ∩ Ici 0).Nonempty := ⟨0, h0I, le_rfl⟩
    set T := sSup (I ∩ Ici 0)
    have hIco : ∀ r ∈ Ico 0 T, r ∈ I := by
      intro r hr
      obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup hne hr.2
      exact hIc 0 h0I s hs.1 ⟨hr.1, hrs.le⟩
    have hlt : ∀ s ∈ I, 0 ≤ s → s < T := by
      intro s hs hs0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hIo s hs
      have hsε : s + ε / 2 ∈ I := hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      have := le_csSup hbdd ⟨hsε, Set.mem_Ici.2 (by linarith)⟩
      linarith
    obtain ⟨U, hU⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hu.continuousOn
    obtain ⟨V, hV⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hv.continuousOn
    obtain ⟨m, M, hm, hb⟩ := p.exists_bounds (u := u) (v := v) (x := x) (T := T) (U := U)
      (V := V)
      (fun t ht => ⟨hu₀ t ht.1, (le_abs_self _).trans (hU t ⟨ht.1, ht.2.le⟩)⟩)
      (fun t ht => ⟨hv₀ t ht.1, (le_abs_self _).trans (hV t ⟨ht.1, ht.2.le⟩)⟩)
      (fun t ht => (hsol t (hIco t ht)).2) (fun t ht => (hsol t (hIco t ht)).1)
    set Kc : Set (ℝ × (Fin 3 → ℝ)) := Icc 0 T ×ˢ Set.pi univ fun _ => Icc m M
    have hKc : IsCompact Kc := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hKD : Kc ⊆ D := fun q hq i => hm.trans_le (hq.2 i (mem_univ i)).1
    obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit Kc hKc hKD
    have hmax : max c 0 ∈ I := by
      rcases le_total c 0 with h | h
      · rw [max_eq_right h]; exact h0I
      · rw [max_eq_left h]; exact hcI
    have hTlt := hlt _ hmax (le_max_right _ _)
    refine hc (max c 0) hmax (le_max_left _ _) ⟨⟨le_max_right _ _, hTlt.le⟩, fun i _ => ?_⟩
    exact hb _ ⟨le_max_right _ _, hTlt⟩ i
  refine ⟨x, hx0, fun t ht => ?_⟩
  obtain ⟨hmem, hder⟩ := hsol t (hglobal ht)
  exact ⟨hder, hmem⟩

/-! ### Linearization -/

/-- **Jacobian matrix of the sensitive–resistant Hahnfeldt model.** At the doses `u, v` and the
state `x = (N₁, N₂, K)`, with `N = N₁ + N₂` and `ℓ = log (N / K)`, the rows are
`(-λ₁ ℓ - λ₁ N₁ / N - τ₁ - β₁ u, -λ₁ N₁ / N + τ₂, λ₁ N₁ / K)`,
`(-λ₂ N₂ / N + τ₁, -λ₂ ℓ - λ₂ N₂ / N - τ₂, λ₂ N₂ / K)` and
`(b - (2 / 3) d K N ^ (-1 / 3), b - (2 / 3) d K N ^ (-1 / 3), -μ - d N ^ (2 / 3) - β u - γ v)`.
On the open positive orthant it is the derivative of `Params.field` (`Params.hasFDerivAt_field`).

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
proof of Proposition 4 (the matrix `J(S)`); the source prints the entries `∂N₁'/∂K` and
`∂N₂'/∂K` as `λᵢ Nᵢ / ((N₁ + N₂) K)` where the derivative is `λᵢ Nᵢ / K` (a derived
correction). -/
noncomputable def jacobian (u v : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p.lam₁ * Real.log ((x 0 + x 1) / x 2) - p.lam₁ * x 0 / (x 0 + x 1) - p.τ₁ - p.β₁ * u,
      -(p.lam₁ * x 0 / (x 0 + x 1)) + p.τ₂, p.lam₁ * x 0 / x 2;
    -(p.lam₂ * x 1 / (x 0 + x 1)) + p.τ₁,
      -p.lam₂ * Real.log ((x 0 + x 1) / x 2) - p.lam₂ * x 1 / (x 0 + x 1) - p.τ₂,
      p.lam₂ * x 1 / x 2;
    p.b - 2 / 3 * p.d * (x 0 + x 1) ^ (-(1 : ℝ) / 3) * x 2,
      p.b - 2 / 3 * p.d * (x 0 + x 1) ^ (-(1 : ℝ) / 3) * x 2,
      -p.μ - p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) - p.β * u - p.γ * v]

/-- **Derivative of the right-hand side.** For constant doses `u, v` and a state `x` with
`N₁, N₂, K > 0`, the map `y ↦ f(u, v, y)` (`f = Params.field`) is differentiable at `x` with
derivative the linear map of the matrix `Params.jacobian u v x`. -/
theorem hasFDerivAt_field (u v : ℝ) {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) :
    HasFDerivAt (p.field u v)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (p.jacobian u v x))) x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hN : 0 < x 0 + x 1 := add_pos h0 h1
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have hNd := (hp 0).add (hp 1)
  have hLd := (hNd.log hN.ne').sub ((hp 2).log h2.ne')
  have hev : (fun y : Fin 3 → ℝ => Real.log ((y 0 + y 1) / y 2)) =ᶠ[𝓝 x]
      fun y => Real.log (y 0 + y 1) - Real.log (y 2) := by
    have hcN : Continuous fun y : Fin 3 → ℝ => y 0 + y 1 := by fun_prop
    have hcK : Continuous fun y : Fin 3 → ℝ => y 2 := by fun_prop
    have hc0 : ∀ᶠ y in 𝓝 x, 0 < y 0 + y 1 := Filter.Tendsto.eventually_const_lt hN hcN.continuousAt
    have hc2 : ∀ᶠ y in 𝓝 x, 0 < y 2 := Filter.Tendsto.eventually_const_lt h2 hcK.continuousAt
    filter_upwards [hc0, hc2] with y hy0 hy2
    exact Real.log_div hy0.ne' hy2.ne'
  have hL := hLd.congr_of_eventuallyEq hev
  have hP := hNd.rpow_const (p := (2 : ℝ) / 3) (Or.inl hN.ne')
  have hpow : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by norm_num
  have hlog := Real.log_div hN.ne' h2.ne'
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine HasFDerivAt.congr_fderiv ((((((hp 0).const_mul (-p.lam₁)).mul hL).sub
      ((hp 0).const_mul p.τ₁)).add ((hp 1).const_mul p.τ₂)).sub
      (((hp 0).const_mul p.β₁).mul_const u)) ?_
    ext w
    simp [jacobian, dotProduct, Fin.sum_univ_three, hlog]
    field_simp
    ring
  · refine HasFDerivAt.congr_fderiv (((((hp 1).const_mul (-p.lam₂)).mul hL).add
      ((hp 0).const_mul p.τ₁)).sub ((hp 1).const_mul p.τ₂)) ?_
    ext w
    simp [jacobian, dotProduct, Fin.sum_univ_three, hlog]
    field_simp
    ring
  · refine HasFDerivAt.congr_fderiv ((((((hp 2).const_mul (-p.μ)).add (hNd.const_mul p.b)).sub
      ((hP.const_mul p.d).mul (hp 2))).sub (((hp 2).const_mul p.β).mul_const u)).sub
      (((hp 2).const_mul p.γ).mul_const v)) ?_
    ext w
    simp [jacobian, dotProduct, Fin.sum_univ_three, hpow]
    ring

/-! ### Stability of the positive steady state -/

-- The characteristic polynomial of a real `3 × 3` matrix `M` is
-- `X³ - tr M X² + (sum of principal 2 × 2 minors) X - det M`.
private theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly = Polynomial.X ^ 3 + Polynomial.C (-(M 0 0 + M 1 1 + M 2 2)) * Polynomial.X ^ 2 +
      Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
        M 1 1 * M 2 2 - M 1 2 * M 2 1) * Polynomial.X + Polynomial.C (-M.det) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  simp
  ring

-- The complex eigenvalues of a real `3 × 3` matrix with characteristic polynomial
-- `X³ + a₂ X² + a₁ X + a₀` are the roots of that cubic.
private theorem mem_spectrum_iff_of_charpoly {M : Matrix (Fin 3) (Fin 3) ℝ} {a₂ a₁ a₀ : ℝ}
    (h : M.charpoly = Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔
      z ^ 3 + (a₂ : ℂ) * z ^ 2 + (a₁ : ℂ) * z + (a₀ : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, h]
  simp [Polynomial.IsRoot]

-- At a positive steady state, the coefficients `a₂`, `a₁`, `a₀` of the characteristic polynomial
-- of the Jacobian, in terms of `N = N₁ + N₂`, `S = λ₁ τ₁ N₁ / N₂ + λ₂ τ₂ N₂ / N₁` and `b N / K`.
private theorem jacobian_coeff_eq {u v : ℝ} {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i)
    (hf : p.field u v x = 0) :
    -(p.jacobian u v x 0 0 + p.jacobian u v x 1 1 + p.jacobian u v x 2 2) =
        p.τ₂ * x 1 / x 0 + p.lam₁ * x 0 / (x 0 + x 1) + p.τ₁ * x 0 / x 1 +
          p.lam₂ * x 1 / (x 0 + x 1) + p.b * (x 0 + x 1) / x 2 ∧
      (p.jacobian u v x 0 0 * p.jacobian u v x 1 1 -
          p.jacobian u v x 0 1 * p.jacobian u v x 1 0 +
          p.jacobian u v x 0 0 * p.jacobian u v x 2 2 -
          p.jacobian u v x 0 2 * p.jacobian u v x 2 0 +
          p.jacobian u v x 1 1 * p.jacobian u v x 2 2 -
          p.jacobian u v x 1 2 * p.jacobian u v x 2 1) =
        (p.lam₁ * p.τ₁ * (x 0 / x 1) + p.lam₂ * p.τ₂ * (x 1 / x 0)) +
          p.b * (x 0 + x 1) / x 2 * (p.τ₁ * (x 0 / x 1) + p.τ₂ * (x 1 / x 0)) +
          2 / 3 * p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) *
            ((p.lam₁ * x 0 + p.lam₂ * x 1) / (x 0 + x 1)) ∧
      -(p.jacobian u v x).det = 2 / 3 * p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) *
        (p.lam₁ * p.τ₁ * (x 0 / x 1) + p.lam₂ * p.τ₂ * (x 1 / x 0)) := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hN : 0 < x 0 + x 1 := add_pos h0 h1
  have e0 : p.field u v x 0 = 0 := congrFun hf 0
  have e1 : p.field u v x 1 = 0 := congrFun hf 1
  have e2 : p.field u v x 2 = 0 := congrFun hf 2
  rw [field_zero] at e0
  rw [field_one] at e1
  rw [field_two] at e2
  have hQ : (x 0 + x 1) ^ (-(1 : ℝ) / 3) = (x 0 + x 1) ^ ((2 : ℝ) / 3) / (x 0 + x 1) := by
    rw [eq_div_iff hN.ne', ← Real.rpow_add_one hN.ne']
    norm_num
  have j00 : p.jacobian u v x 0 0 = -(p.τ₂ * x 1 / x 0) - p.lam₁ * x 0 / (x 0 + x 1) := by
    change -p.lam₁ * Real.log ((x 0 + x 1) / x 2) - p.lam₁ * x 0 / (x 0 + x 1) - p.τ₁ -
      p.β₁ * u = _
    field_simp
    linear_combination (x 0 + x 1) * e0
  have j11 : p.jacobian u v x 1 1 = -(p.τ₁ * x 0 / x 1) - p.lam₂ * x 1 / (x 0 + x 1) := by
    change -p.lam₂ * Real.log ((x 0 + x 1) / x 2) - p.lam₂ * x 1 / (x 0 + x 1) - p.τ₂ = _
    field_simp
    linear_combination (x 0 + x 1) * e1
  have j22 : p.jacobian u v x 2 2 = -(p.b * (x 0 + x 1) / x 2) := by
    change -p.μ - p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) - p.β * u - p.γ * v = _
    field_simp
    linear_combination e2
  have j01 : p.jacobian u v x 0 1 = -(p.lam₁ * x 0 / (x 0 + x 1)) + p.τ₂ := rfl
  have j02 : p.jacobian u v x 0 2 = p.lam₁ * x 0 / x 2 := rfl
  have j10 : p.jacobian u v x 1 0 = -(p.lam₂ * x 1 / (x 0 + x 1)) + p.τ₁ := rfl
  have j12 : p.jacobian u v x 1 2 = p.lam₂ * x 1 / x 2 := rfl
  have j20 : p.jacobian u v x 2 0 =
      p.b - 2 / 3 * p.d * ((x 0 + x 1) ^ ((2 : ℝ) / 3) / (x 0 + x 1)) * x 2 := by
    rw [← hQ]; rfl
  have j21 : p.jacobian u v x 2 1 =
      p.b - 2 / 3 * p.d * ((x 0 + x 1) ^ ((2 : ℝ) / 3) / (x 0 + x 1)) * x 2 := by
    rw [← hQ]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [j00, j11, j22]
    ring
  · rw [j00, j11, j22, j01, j02, j10, j12, j20, j21]
    field_simp
    ring
  · rw [Matrix.det_fin_three, j00, j11, j22, j01, j02, j10, j12, j20, j21]
    field_simp
    ring

-- At a positive steady state with `μ + β u + γ v ≥ 0`, the Jacobian satisfies the Routh–Hurwitz
-- inequalities `a₂ > 0`, `a₀ > 0` and `a₀ < a₂ a₁`.
private theorem jacobian_coeff_pos {u v : ℝ} (huv : 0 ≤ p.μ + p.β * u + p.γ * v)
    {x : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) (hf : p.field u v x = 0) :
    0 < -(p.jacobian u v x 0 0 + p.jacobian u v x 1 1 + p.jacobian u v x 2 2) ∧
      0 < -(p.jacobian u v x).det ∧
      -(p.jacobian u v x).det <
        -(p.jacobian u v x 0 0 + p.jacobian u v x 1 1 + p.jacobian u v x 2 2) *
          (p.jacobian u v x 0 0 * p.jacobian u v x 1 1 -
            p.jacobian u v x 0 1 * p.jacobian u v x 1 0 +
            p.jacobian u v x 0 0 * p.jacobian u v x 2 2 -
            p.jacobian u v x 0 2 * p.jacobian u v x 2 0 +
            p.jacobian u v x 1 1 * p.jacobian u v x 2 2 -
            p.jacobian u v x 1 2 * p.jacobian u v x 2 1) := by
  obtain ⟨ha₂, ha₁, ha₀⟩ := p.jacobian_coeff_eq hx hf
  rw [ha₂, ha₁, ha₀]
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hN : 0 < x 0 + x 1 := add_pos h0 h1
  have hP : 0 < (x 0 + x 1) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hN _
  have e2 : p.field u v x 2 = 0 := congrFun hf 2
  rw [field_two] at e2
  -- `e = b N / K = μ + d N^{2/3} + β u + γ v ≥ d N^{2/3}`
  have he : p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) ≤ p.b * (x 0 + x 1) / x 2 := by
    rw [le_div_iff₀ h2]
    nlinarith
  have hS : 0 < p.lam₁ * p.τ₁ * (x 0 / x 1) + p.lam₂ * p.τ₂ * (x 1 / x 0) := by
    have := mul_pos (mul_pos p.lam₁_pos p.τ₁_pos) (div_pos h0 h1)
    have := mul_pos (mul_pos p.lam₂_pos p.τ₂_pos) (div_pos h1 h0)
    linarith
  set S := p.lam₁ * p.τ₁ * (x 0 / x 1) + p.lam₂ * p.τ₂ * (x 1 / x 0)
  set e := p.b * (x 0 + x 1) / x 2
  set D := p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3)
  have hD : 0 < D := mul_pos p.d_pos hP
  have hY : 0 ≤ p.τ₂ * x 1 / x 0 + p.lam₁ * x 0 / (x 0 + x 1) + p.τ₁ * x 0 / x 1 +
      p.lam₂ * x 1 / (x 0 + x 1) := by
    have := div_pos (mul_pos p.τ₂_pos h1) h0
    have := div_pos (mul_pos p.lam₁_pos h0) hN
    have := div_pos (mul_pos p.τ₁_pos h0) h1
    have := div_pos (mul_pos p.lam₂_pos h1) hN
    linarith
  have hX : 0 ≤ e * (p.τ₁ * (x 0 / x 1) + p.τ₂ * (x 1 / x 0)) +
      2 / 3 * D * ((p.lam₁ * x 0 + p.lam₂ * x 1) / (x 0 + x 1)) := by
    have he0 : 0 ≤ e := div_nonneg (mul_nonneg p.b_pos.le hN.le) h2.le
    have hT1 : 0 ≤ p.τ₁ * (x 0 / x 1) + p.τ₂ * (x 1 / x 0) :=
      add_nonneg (mul_nonneg p.τ₁_pos.le (div_pos h0 h1).le)
        (mul_nonneg p.τ₂_pos.le (div_pos h1 h0).le)
    have hT2 : 0 ≤ (p.lam₁ * x 0 + p.lam₂ * x 1) / (x 0 + x 1) :=
      div_nonneg (add_nonneg (mul_pos p.lam₁_pos h0).le (mul_pos p.lam₂_pos h1).le) hN.le
    exact add_nonneg (mul_nonneg he0 hT1) (mul_nonneg (mul_nonneg (by norm_num) hD.le) hT2)
  have hD' : 2 / 3 * p.d * (x 0 + x 1) ^ ((2 : ℝ) / 3) = 2 / 3 * D := by ring
  rw [hD']
  refine ⟨by linarith, mul_pos (mul_pos (by norm_num) hD) hS, ?_⟩
  nlinarith [mul_nonneg hY (add_nonneg hS.le hX), mul_nonneg (hD.le.trans he) hX,
    mul_lt_mul_of_pos_right (show 2 / 3 * D < e by linarith) hS]

/-- **Hurwitz stability of every positive steady state.** For constant doses `u, v ≥ 0` and a state
`x` with `N₁, N₂, K > 0` and `f(u, v, x) = 0` (`f = Params.field`), every complex eigenvalue of the
Jacobian `Params.jacobian u v x` has negative real part.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 4 and its proof (Routh–Hurwitz criterion), corrected: with the derivative entries
`∂Nᵢ'/∂K = λᵢ Nᵢ / K` the constant coefficient is always positive, so no condition beyond
existence is needed (a derived correction of the source's condition (7)). -/
theorem isHurwitz_jacobian {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {x : Fin 3 → ℝ}
    (hx : ∀ i, 0 < x i) (hf : p.field u v x = 0) : (p.jacobian u v x).IsHurwitz := by
  have huv : 0 ≤ p.μ + p.β * u + p.γ * v := by
    have := mul_nonneg p.β_nonneg hu
    have := mul_nonneg p.γ_nonneg hv
    linarith [p.μ_nonneg]
  obtain ⟨h₂, h₀, h⟩ := p.jacobian_coeff_pos huv hx hf
  intro z hz
  rw [mem_spectrum_iff_of_charpoly (charpoly_fin_three _)] at hz
  exact (MetaMathlibExt.routhHurwitzCubic_iff _ _ _).2 ⟨h₂, h₀, h⟩ z hz

/-- **Characteristic polynomial at the positive steady state.** For constant doses `u, v ≥ 0`
with `b e^α - μ - β u - γ v > 0`, the characteristic polynomial of the Jacobian at the steady
state `(N̄₁, N̄₂, K̄) = Params.steadyState u v` is `X³ + a₂ X² + a₁ X + a₀` with `a₂ > 0`, `a₀ > 0`,
`a₀ < a₂ a₁` and
`a₀ = 2 d K̄ ^ (2 / 3) e^{2α/3} (λ₁ τ₁ R² + λ₂ τ₂) / (3 R)`, where `K̄ = Params.capacity u v`,
`α = Params.logRatio u` and `R = Params.ratio u`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
proof of Proposition 4 (the polynomial `P(λ)`), with the corrected entries `∂Nᵢ'/∂K` of
`Params.jacobian` (the stated `a₀` is derived). -/
theorem charpoly_jacobian_steadyState {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 < p.margin u v) :
    ∃ a₂ a₁ a₀ : ℝ, (p.jacobian u v (p.steadyState u v)).charpoly =
        Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
          Polynomial.C a₀ ∧
      0 < a₂ ∧ 0 < a₀ ∧ a₀ < a₂ * a₁ ∧
      a₀ = 2 * p.d * p.capacity u v ^ ((2 : ℝ) / 3) * Real.exp (2 * p.logRatio u / 3) *
        (p.lam₁ * p.τ₁ * p.ratio u ^ 2 + p.lam₂ * p.τ₂) / (3 * p.ratio u) := by
  have huv : 0 ≤ p.μ + p.β * u + p.γ * v := by
    have := mul_nonneg p.β_nonneg hu
    have := mul_nonneg p.γ_nonneg hv
    linarith [p.μ_nonneg]
  have hx := p.steadyState_pos h
  have hf := (p.field_eq_zero_iff hx).2 ⟨h, rfl⟩
  obtain ⟨h₂, h₀, hlt⟩ := p.jacobian_coeff_pos huv hx hf
  refine ⟨_, _, _, charpoly_fin_three _, h₂, h₀, hlt, ?_⟩
  obtain ⟨-, -, ha₀⟩ := p.jacobian_coeff_eq hx hf
  rw [ha₀, p.steadyState_add, p.steadyState_zero_eq]
  have hK := p.capacity_pos h
  have hR := p.ratio_pos u
  have h1 := hx 1
  rw [Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul]
  have he : p.logRatio u * (2 / 3) = 2 * p.logRatio u / 3 := by ring
  rw [he]
  field_simp

/-- **The steady state is locally exponentially stable.** For constant doses `u, v ≥ 0` with
`b e^α - μ - β u - γ v > 0` (`α = Params.logRatio u`), there are `δ, C, r > 0` such that every
initial state `x₀` with `‖x₀ - (N̄₁, N̄₂, K̄)‖ < δ` (sup norm, `Params.steadyState u v`) starts a
solution of `x' = f(u, v, x)` (`f = Params.field`) defined for all `t ≥ 0`, and every such solution
with `x(0) = x₀` satisfies `‖x(t) - (N̄₁, N̄₂, K̄)‖ ≤ C e^{-r t} ‖x₀ - (N̄₁, N̄₂, K̄)‖` for all
`t ≥ 0`.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 4 (local stability), with the correction of `Params.isHurwitz_jacobian`; Lyapunov's
indirect method is `MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`
and existence is `Params.exists_forall_hasDerivAt`. -/
theorem steadyState_locallyExponentiallyStable {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : 0 < p.margin u v) :
    ∃ δ C r : ℝ, 0 < δ ∧ 0 < C ∧ 0 < r ∧ ∀ x₀ : Fin 3 → ℝ, ‖x₀ - p.steadyState u v‖ < δ →
      (∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ ∀ t, 0 ≤ t → HasDerivAt x (p.field u v (x t)) t) ∧
      ∀ x : ℝ → Fin 3 → ℝ, x 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt x (p.field u v (x t)) t) →
        ∀ t, 0 ≤ t →
          ‖x t - p.steadyState u v‖ ≤ C * Real.exp (-(r * t)) * ‖x₀ - p.steadyState u v‖ := by
  have hx := p.steadyState_pos h
  have hf := (p.field_eq_zero_iff hx).2 ⟨h, rfl⟩
  obtain ⟨δ, C, r, hδ, hC, hr, hdec⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hf
      (p.hasFDerivAt_field u v hx) (p.isHurwitz_jacobian hu hv hx hf)
  set m := min (min (p.steadyState u v 0) (p.steadyState u v 1)) (p.steadyState u v 2)
  have hm : 0 < m := lt_min (lt_min (hx 0) (hx 1)) (hx 2)
  have hmi : ∀ i, m ≤ p.steadyState u v i := by
    intro i
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  refine ⟨min δ m, C, r, lt_min hδ hm, hC, hr, fun x₀ hx₀ => ⟨?_, ?_⟩⟩
  · have hpos : ∀ i, 0 < x₀ i := by
      intro i
      have h1 := norm_le_pi_norm (x₀ - p.steadyState u v) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at h1
      have h2 := neg_abs_le (x₀ i - p.steadyState u v i)
      have h3 := hx₀.trans_le (min_le_right _ _)
      linarith [hmi i]
    obtain ⟨x, hx0, hsol⟩ := p.exists_forall_hasDerivAt (u := fun _ => u) (v := fun _ => v)
      continuous_const continuous_const (fun _ _ => hu) (fun _ _ => hv) hpos
    exact ⟨x, hx0, fun t ht => (hsol t ht).1⟩
  · intro x hx0 hsol t ht
    have := hdec x hsol (by rw [hx0]; exact hx₀.trans_le (min_le_left _ _)) t ht
    rwa [hx0] at this

/-- **A sufficient condition for existence and stability.** For constant doses `u, v ≥ 0` with
`b e^α - μ - β u - γ v > d` (`α = Params.logRatio u`), the margin `b e^α - μ - β u - γ v` is
positive, so the positive steady state `(N̄₁, N̄₂, K̄) = Params.steadyState u v` exists
(`Params.existsUnique_steadyState_iff`), its tumour volume satisfies `N̄₁ + N̄₂ = K̄ e^α > 1`
(`K̄ = Params.capacity u v`, `Params.steadyState_add`), and its Jacobian is Hurwitz.

Source: M. Bodzioch, P. Bajger, U. Foryś, J. Cancer Res. Clin. Oncol. 147 (2021), Appendix,
Proposition 5 and condition (8). -/
theorem steadyState_of_d_lt_margin {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : p.d < p.margin u v) :
    0 < p.margin u v ∧ 1 < p.capacity u v * Real.exp (p.logRatio u) ∧
      (p.jacobian u v (p.steadyState u v)).IsHurwitz := by
  have hm : 0 < p.margin u v := p.d_pos.trans h
  refine ⟨hm, ?_, ?_⟩
  · rw [p.capacity_mul_exp hm]
    exact Real.one_lt_rpow ((one_lt_div p.d_pos).2 h) (by norm_num)
  · have hx := p.steadyState_pos hm
    exact p.isHurwitz_jacobian hu hv hx ((p.field_eq_zero_iff hx).2 ⟨hm, rfl⟩)

/-- **The composition ratio does not increase with the chemotherapeutic dose.** The ratio
`R(u) = Params.ratio u` is antitone in `u` over all real `u`: if `u ≤ u'`, then `R(u') ≤ R(u)`.
At a positive steady state `(N₁, N₂, K)` for the doses `u` and any `v`, `R(u) = N₁ / N₂`
(`Params.field_eq_zero_iff`). -/
theorem ratio_antitone : Antitone p.ratio := by
  intro u u' huu'
  by_contra hlt
  push Not at hlt
  have hR := p.ratio_pos u
  have hq := p.quad_ratio u
  have hq' := p.quad_ratio u'
  have hB : p.quadB u ≤ p.quadB u' := by
    unfold quadB
    have := mul_le_mul_of_nonneg_left huu' (mul_nonneg p.β₁_nonneg p.lam₂_pos.le)
    nlinarith
  have hA := p.quadA_pos
  have hpos : 0 < p.quadA * p.ratio u + p.quadB u := by
    have h1 : p.ratio u * (p.quadA * p.ratio u + p.quadB u) = -p.quadC := by
      linear_combination hq
    have := p.quadC_neg
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hR.le hn]
  nlinarith [mul_le_mul_of_nonneg_right hB (p.ratio_pos u').le,
    mul_pos (sub_pos.2 hlt) (by nlinarith : 0 < p.quadA * (p.ratio u + p.ratio u') + p.quadB u)]

end Params

end Domains.Biology.CancerGenomics.SensitiveResistantHahnfeldt
