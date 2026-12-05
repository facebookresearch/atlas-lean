/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cutoff for the logistic SIS epidemic with self-infection

In a population of size `N`, let `X_N(t) ∈ {0, …, N}` be the number of infected individuals
in the continuous-time Markov chain with transitions `x → x + 1` at rate
`λ x (N - x) / N + ε (N - x)` and `x → x - 1` at rate `μ x`, with fixed constants
`λ, μ, ε > 0` (contact infection, recovery, external infection). Its fluid limit is
`ẋ = λx(1-x) + ε(1-x) - μx`, whose unique equilibrium `x⋆ ∈ (0, 1)` is globally attracting
on `[0, 1]`. Because `ε > 0`, the chain is irreducible with stationary law `π_N`.

A sequence of chains has cutoff at `t_N` with window `ω_N = o(t_N)` if the worst-case total
variation distance `ρ_N(t) = max_x ‖P^t_N(x, ·) - π_N‖_TV` satisfies
`lim_{s→∞} liminf_N ρ_N(t_N - sω_N) = 1` and `lim_{s→∞} limsup_N ρ_N(t_N + sω_N) = 0`.

He, Luczak and Ross (Theorem 1.2) proved that the chains `(X_N)` exhibit cutoff at
`t_N = (1/2J) log N` with a window of constant size, where
`J = √((λ-μ-ε)² + 4λε)`.

The chain is the continuous-time Markov chain of
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path`, studied here through its
transition semigroup `ProbabilityTheory.ctmcTransition`; total variation is
`MathlibExt.Probability.MarkovMixing.tvDist`. The deterministic logistic SIS model is in
`Domains.Biology.Epidemiology.SIS`.

Sources: R. He, M. Luczak and N. Ross, "Cutoff for the logistic SIS epidemic model with
self-infection", Adv. Appl. Probab. 57 (2025), 1456–1483,
https://doi.org/10.1017/apr.2025.16; numbering as in arXiv:2407.18446: Definition 1.1,
Theorem 1.2 and Proposition 2.1.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISLogisticCutoffWanted

open ProbabilityTheory Filter Topology Matrix MathlibExt.Probability.MarkovMixing

/-- The rate matrix of the SIS logistic chain with self-infection on the states `0, …, N`:
from `x` the chain jumps to `x + 1` at rate `λ x (N - x) / N + ε (N - x)` and to `x - 1`
at rate `μ x`; the diagonal entry is minus the total rate. It is a rate matrix
(`IsRateMatrix`) whenever `λ, μ, ε ≥ 0`. -/
noncomputable def sisRateMatrix (N : ℕ) (lam mu eps : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) + 1 then
      lam * (i : ℝ) * ((N : ℝ) - (i : ℝ)) / (N : ℝ) + eps * ((N : ℝ) - (i : ℝ))
    else if (j : ℕ) + 1 = (i : ℕ) then mu * (i : ℝ)
    else if j = i then
      -(lam * (i : ℝ) * ((N : ℝ) - (i : ℝ)) / (N : ℝ) + eps * ((N : ℝ) - (i : ℝ))
        + mu * (i : ℝ))
    else 0

/-- The constant `J = √((λ-μ-ε)² + 4λε)` setting the cutoff time (He, Luczak and Ross,
Theorem 1.2). -/
noncomputable def cutoffJ (lam mu eps : ℝ) : ℝ :=
  Real.sqrt ((lam - mu - eps) ^ 2 + 4 * lam * eps)

/-- The cutoff time `t_N = (1/2J) log N` (He, Luczak and Ross, Theorem 1.2). -/
noncomputable def cutoffTime (N : ℕ) (lam mu eps : ℝ) : ℝ :=
  (1 / (2 * cutoffJ lam mu eps)) * Real.log N

/-- The worst-case total variation distance `ρ_N(t) = max_x ‖P^t_N(x, ·) - π‖_TV` from the
transition semigroup at time `t` to `π`, over all initial states `x`. -/
noncomputable def worstTV (N : ℕ) (lam mu eps t : ℝ) (π : Fin (N + 1) → ℝ) : ℝ :=
  ⨆ (x : Fin (N + 1)), tvDist (fun y => ctmcTransition (sisRateMatrix N lam mu eps) t x y) π

/-- **Cutoff for the logistic SIS epidemic with self-infection.** He, Luczak and Ross
(Theorem 1.2): with fixed `λ, μ, ε > 0`, each chain is irreducible with stationary law
`π_N`, and the chains `(X_N)` exhibit cutoff at `t_N = (1/2J) log N` with a window of
constant size: for some constant `w > 0`, `lim_{s→∞} liminf_N ρ_N(t_N - sw) = 1` and
`lim_{s→∞} limsup_N ρ_N(t_N + sw) = 0`.
(`hQ` records that each `sisRateMatrix` is a rate matrix, which holds since the rates are
nonnegative.)

Source: He, Luczak and Ross (2025), Theorem 1.2. -/
theorem_wanted cutoff (lam mu eps : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (heps : 0 < eps)
    (hQ : ∀ N, IsRateMatrix (sisRateMatrix N lam mu eps)) :
    ∃ π : (N : ℕ) → Fin (N + 1) → ℝ,
      (∀ N x, 0 ≤ π N x) ∧
      (∀ N, ∑ x, π N x = 1) ∧
      (∀ N, (π N) ᵥ* sisRateMatrix N lam mu eps = 0) ∧
      ∃ w : ℝ, 0 < w ∧
        Tendsto (fun s : ℝ => liminf (fun N : ℕ =>
          worstTV N lam mu eps (cutoffTime N lam mu eps - s * w) (π N)) atTop) atTop (𝓝 1) ∧
        Tendsto (fun s : ℝ => limsup (fun N : ℕ =>
          worstTV N lam mu eps (cutoffTime N lam mu eps + s * w) (π N)) atTop) atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.SISLogisticCutoffWanted
