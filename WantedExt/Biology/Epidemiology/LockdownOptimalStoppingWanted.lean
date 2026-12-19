/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.LockdownOptimalStopping

/-!
# Nested optimal stopping for lockdown entry and exit in a stochastic SIR chain

The stochastic SIR chain on `E = {(i, r) ∈ ℕ² | i + r ≤ N}`, its generators `Q^m` in the two
policy modes, the running costs `c_m`, the expected discounted costs of stopping and the three
value functions `G`, `F` and `V` are defined in
`Domains.Biology.Epidemiology.LockdownOptimalStopping`, which also proves that the generators
are rate matrices, that `q_{xx} = -(λ(x) + μ(x))` and that the rows of the absorbing states
vanish. The statement below is Propositions 1–3 of N. F. D. Huberts and J. J. J. Thijssen,
*Optimal timing of non-pharmaceutical interventions during an epidemic*, European Journal of
Operational Research 305(3) (2023) 1366–1389, <https://doi.org/10.1016/j.ejor.2022.06.034>.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LockdownOptimalStoppingWanted

open Domains.Biology.Epidemiology.LockdownOptimalStopping
open MeasureTheory ProbabilityTheory

/-- **Nested optimal stopping for lockdown entry and exit in a stochastic SIR chain** (Huberts and
Thijssen). A population of `N` individuals has `i` infected and `r` removed members and
`S(i, r) = N - i - r` susceptible ones; the state `x = (i, r)` lies in
`E = {(i, r) ∈ ℕ² | i + r ≤ N}` (`State N`). In policy mode `m ∈ {0, 1}` (`0` no lockdown, `1`
lockdown) the chain has generator `Q^m = (q^m_{xy})` (`Params.generator`): for `y ≠ x`,
`q^m_{xy} = λ_m(x) = β_m i S(x) / N` if `y - x = (1, 0)`, `q^m_{xy} = μ_m(x) = γ_m i` if
`y - x = (-1, 1)` and `q^m_{xy} = 0` otherwise, with `q^m_{xx} = -∑_{y ≠ x} q^m_{xy}`. The data
(`Params`) are `β_m > 0`, `γ_m > 0`, a function `δ_E : E → [0, ∞)` with `δ_E(0, r) = 0`, `δ_L > 0`,
the sunk costs `K_{01} ≥ 0` of entering and `K_{10} ≥ 0` of exiting the lockdown, and a discount
rate `ρ > 0`; the running costs are
`c_m(i, r) = δ_E(i, r) i + δ_L 1{m = 1}` (`Params.cost`). The absorbing set is
`Λ = {(i, r) ∈ E | i = 0}`.

Write `E^m_x` for the expectation for the chain `X` with generator `Q^m` started at `x`, the path
`ProbabilityTheory.ctmcPath` under the law `ProbabilityTheory.ctmcInputMeasure` of its driving
steps, and let `τ` run over the stopping times, valued in `[0, ∞]`, of the natural filtration of
`X` (`pathFiltration`). The values are
`G(x) = E⁰_x ∫_0^∞ e^{-ρt} c_0(X_t) dt` after the lockdown (`Params.postValue`),
`F(x) = inf_τ E¹_x [e^{-ρτ} (G(X_τ) + K_{10}) + ∫_0^τ e^{-ρt} c_1(X_t) dt]` in lockdown
(`Params.exitValue`) and
`V(x) = inf_τ E⁰_x [e^{-ρτ} (F(X_τ) + K_{01}) + ∫_0^τ e^{-ρt} c_0(X_t) dt]` before the lockdown
(`Params.entryValue`), the term `e^{-ρτ} (…)` being `0` where `τ = ∞` (`stoppedCost`,
`stoppingValue`). For `φ : E → ℝ` write
`C^m_c φ (x) = c(x) / (ρ - q^m_{xx}) + ∑_{y ≠ x} q^m_{xy} / (ρ - q^m_{xx}) φ(y)`
(`continuationCost`). Then:

1. (Proposition 1) For every `x ∈ E`, `G(x) = C⁰_{c_0} G (x)`, and `G(x) = c_0(x) / ρ` for
   `x ∈ Λ`.
2. (Proposition 2) `F ≥ 0` and `F(x) = min {G(x) + K_{10}, C¹_{c_1} F (x)}` for every `x ∈ E`,
   and every `φ : E → [0, ∞)` with `φ(x) = min {G(x) + K_{10}, C¹_{c_1} φ (x)}` for every `x`
   equals `F`: `F` is the unique such function. The first exit time
   `τ_{C_1} = inf {t ≥ 0 | X_t ∉ C_1}` of `C_1 = {x ∈ E | F(x) < G(x) + K_{10}}`
   (`ProbabilityTheory.ctmcHittingTime` of the complement) is a stopping time, and it is optimal:
   its expected discounted cost from every `x` is `F(x)`.
3. (Proposition 3) The same holds for `V` with `F(x) + K_{01}`, `c_0` and `Q⁰` in place of
   `G(x) + K_{10}`, `c_1` and `Q¹`: `V ≥ 0`, `V` is the unique function `ψ : E → [0, ∞)` with
   `ψ(x) = min {F(x) + K_{01}, C⁰_{c_0} ψ (x)}`, and the first exit time of
   `C_0 = {x ∈ E | V(x) < F(x) + K_{01}}` is an optimal stopping time.

The source poses the nested problem of choosing a lockdown entry time `τ₁` and a later exit time
`τ₂` (its equation (3)) and solves it backwards as the problems (4), (7) and (9) for `G`, `F`
and `V`; the statement is about those three problems.

Source: N. F. D. Huberts and J. J. J. Thijssen, *Optimal timing of non-pharmaceutical
interventions during an epidemic*, European Journal of Operational Research 305(3) (2023)
1366–1389, Section 2 (equations (1)–(3)), Section 3 (equations (4)–(10), Propositions 1–3) and
Appendix A. -/
theorem_wanted nested_optimal_stopping_lockdown {N : ℕ} (p : Params N) :
    ((∀ x, p.postValue x = continuationCost (p.generator 0) p.ρ (p.cost 0) p.postValue x) ∧
      ∀ x : State N, x.infected = 0 → p.postValue x = p.cost 0 x / p.ρ) ∧
    ((∀ x, 0 ≤ p.exitValue x) ∧
      (∀ x, p.exitValue x = min (p.postValue x + p.K10)
        (continuationCost (p.generator 1) p.ρ (p.cost 1) p.exitValue x)) ∧
      (∀ φ : State N → ℝ, (∀ x, 0 ≤ φ x) →
        (∀ x, φ x = min (p.postValue x + p.K10)
          (continuationCost (p.generator 1) p.ρ (p.cost 1) φ x)) → φ = p.exitValue) ∧
      ∀ x, IsStoppingTime (pathFiltration (p.generator 1) x)
          (ctmcHittingTime (p.generator 1) x {y | p.exitValue y < p.postValue y + p.K10}ᶜ) ∧
        stoppedCost (p.isRateMatrix 1) p.ρ (p.cost 1) (fun y => p.postValue y + p.K10)
          (ctmcHittingTime (p.generator 1) x {y | p.exitValue y < p.postValue y + p.K10}ᶜ)
          x = p.exitValue x) ∧
    ((∀ x, 0 ≤ p.entryValue x) ∧
      (∀ x, p.entryValue x = min (p.exitValue x + p.K01)
        (continuationCost (p.generator 0) p.ρ (p.cost 0) p.entryValue x)) ∧
      (∀ ψ : State N → ℝ, (∀ x, 0 ≤ ψ x) →
        (∀ x, ψ x = min (p.exitValue x + p.K01)
          (continuationCost (p.generator 0) p.ρ (p.cost 0) ψ x)) → ψ = p.entryValue) ∧
      ∀ x, IsStoppingTime (pathFiltration (p.generator 0) x)
          (ctmcHittingTime (p.generator 0) x {y | p.entryValue y < p.exitValue y + p.K01}ᶜ) ∧
        stoppedCost (p.isRateMatrix 0) p.ρ (p.cost 0) (fun y => p.exitValue y + p.K01)
          (ctmcHittingTime (p.generator 0) x {y | p.entryValue y < p.exitValue y + p.K01}ᶜ)
          x = p.entryValue x)

end WantedExt.Biology.Epidemiology.LockdownOptimalStoppingWanted
