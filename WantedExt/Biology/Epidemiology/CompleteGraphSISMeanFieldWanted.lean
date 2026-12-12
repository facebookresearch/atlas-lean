/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Moment bounds and the mean-square mean-field limit of the SIS epidemic

Armbruster and Beck study the stochastic SIS (logistic) epidemic on the
complete graph with `n` nodes, in which each infected node infects each
susceptible neighbour at rate `τ / n` and recovers at rate `γ`, and compare
the infected fraction `iₙ(t) = Iₙ(t) / n` with the solution `y` of the
mean-field logistic equation `y' = τ y (1 - y) - γ y`. Their Theorem 1 bounds
the first two moments of `iₙ(t)` between the solution `(z₁ₙ, z₂ₙ)` of a closed
two-dimensional system and the mean-field solution, and their Proposition 2
derives from it that `iₙ` converges to `y` uniformly in mean square on every
finite interval.

The process is the continuous-time Markov chain of `sisRateMatrix` on the
complete graph `⊤` with infection rate `τ / n` and recovery rate `γ`: the
state is the set of infected nodes, a node `i` outside the set becomes
infected at rate `(τ / n) · #{j ∈ S | j ~ i}`, which on the complete graph is
`(τ / n) · |S|`, and a node inside it recovers at rate `γ`. The initial set is
deterministic with `|S₀| = u n`, the page's `iₙ(0) = u`. Expectations are
integrals against `ctmcInputMeasure`, the law of the step sequence driving the
chain.

The hypotheses on `y`, `z₁` and `z₂` are the page's initial value problems,
written through `HasDerivAt`; the power `z₂ ^ (3/2)` is the real power, which
is where the page's Jensen-type closure `E[i³] ≥ E[i²]^(3/2)` puts it. Uniform
convergence on compact time intervals is `TendstoUniformlyOn` on
`Set.Icc 0 T`, and the mean-square conclusion is the page's
`sup_{t ≤ T} E[|iₙ(t) - y(t)|²] → 0`, written as the `ε`-statement so that no
supremum has to be shown to exist.

Sources: Benjamin Armbruster and Ekkehard Beck, "An elementary proof of
convergence to the mean-field equations for an epidemic model", IMA Journal of
Applied Mathematics 82(1) (2017), 152-157,
https://doi.org/10.1093/imamat/hxw010; read in arXiv:1501.03250, Section 2
(Theorem 1) and Section 3 (Proposition 2), whose numbering is used here,
https://doi.org/10.48550/arXiv.1501.03250.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CompleteGraphSISMeanFieldWanted

open MeasureTheory ProbabilityTheory Finset Filter Topology
open WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
open scoped NNReal ENNReal

/-- The rate matrix of the stochastic SIS epidemic on the complete graph with
`n` nodes, infection rate `τ / n` across each susceptible-infected pair and
recovery rate `γ`. -/
noncomputable def completeSISRateMatrix (n : ℕ) (τ γ : ℝ) :
    Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ :=
  sisRateMatrix (⊤ : SimpleGraph (Fin n)) (τ / n) γ

/-- The infected fraction `iₙ(t) = Iₙ(t) / n` of the SIS epidemic on the
complete graph with `n` nodes started from the set `S₀`, along the path driven
by the step sequence `ω`. -/
noncomputable def infectedFraction (n : ℕ) (τ γ : ℝ) (S₀ : Finset (Fin n))
    (ω : ℕ → (Finset (Fin n) → Finset (Fin n)) × ℝ) (t : ℝ≥0) : ℝ :=
  ((ctmcPath (completeSISRateMatrix n τ γ) S₀ ω t).card : ℝ) / n

/-- `y` solves the mean-field (logistic) equation `y' = τ y (1 - y) - γ y`
with `y 0 = u`. -/
def IsMeanFieldSolution (τ γ u : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = u ∧ ∀ t : ℝ, HasDerivAt y (τ * y t * (1 - y t) - γ * y t) t

/-- `(z₁, z₂)` solves the closed moment system of the page at population size
`n`: `z₁' = τ (z₁ - z₂) - γ z₁`,
`z₂' = 2 τ (z₂ - z₂ ^ (3/2)) - 2 γ z₂ + (τ + γ) / n`, started at `z₁ 0 = u`
and `z₂ 0 = u²`. -/
def IsMomentSystemSolution (n : ℕ) (τ γ u : ℝ) (z₁ z₂ : ℝ → ℝ) : Prop :=
  z₁ 0 = u ∧ z₂ 0 = u ^ 2 ∧
    (∀ t : ℝ, HasDerivAt z₁ (τ * (z₁ t - z₂ t) - γ * z₁ t) t) ∧
    (∀ t : ℝ, HasDerivAt z₂
      (2 * τ * (z₂ t - z₂ t ^ ((3 : ℝ) / 2)) - 2 * γ * z₂ t + (τ + γ) / n) t)

/-- **Moment bounds for the stochastic SIS epidemic** (Armbruster and Beck,
Theorem 1). On the complete graph with `n` nodes, with infection rate `τ / n`,
recovery rate `γ` and a deterministic initial set of `u n` infected nodes, the
mean-field solution `y` bounds the expected infected fraction from above, the
first component `z₁` of the moment system bounds it from below, and the second
moment lies between `z₁²` and `z₂`, at every time `t ≥ 0`.

Source: B. Armbruster and E. Beck, "An elementary proof of convergence to the
mean-field equations for an epidemic model", IMA J. Appl. Math. 82(1) (2017),
152-157, Theorem 1 (Section 2 of arXiv:1501.03250). -/
theorem_wanted expectation_mem_Icc (n : ℕ) (hn : 0 < n) (τ γ u : ℝ) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (S₀ : Finset (Fin n))
    (hS₀ : (S₀.card : ℝ) = u * n)
    (hQ : IsRateMatrix (completeSISRateMatrix n τ γ))
    (y z₁ z₂ : ℝ → ℝ) (hy : IsMeanFieldSolution τ γ u y)
    (hz : IsMomentSystemSolution n τ γ u z₁ z₂) (t : ℝ≥0) :
    z₁ (t : ℝ) ≤ ∫ ω, infectedFraction n τ γ S₀ ω t ∂(ctmcInputMeasure hQ) ∧
      ∫ ω, infectedFraction n τ γ S₀ ω t ∂(ctmcInputMeasure hQ) ≤ y (t : ℝ) ∧
      z₁ (t : ℝ) ^ 2 ≤
        ∫ ω, infectedFraction n τ γ S₀ ω t ^ 2 ∂(ctmcInputMeasure hQ) ∧
      ∫ ω, infectedFraction n τ γ S₀ ω t ^ 2 ∂(ctmcInputMeasure hQ) ≤ z₂ (t : ℝ)

/-- **The moment system converges to the mean-field solution** (Armbruster and
Beck, Theorem 1). As the population size grows, the solutions of the closed
moment system converge to the mean-field solution and its square, uniformly on
every compact time interval.

Source: B. Armbruster and E. Beck, "An elementary proof of convergence to the
mean-field equations for an epidemic model", IMA J. Appl. Math. 82(1) (2017),
152-157, Theorem 1 (Section 2 of arXiv:1501.03250). -/
theorem_wanted tendstoUniformlyOn_momentSystem (τ γ u T : ℝ) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (hT : 0 ≤ T) (y : ℝ → ℝ)
    (hy : IsMeanFieldSolution τ γ u y) (z₁ z₂ : ℕ → ℝ → ℝ)
    (hz : ∀ n, 0 < n → IsMomentSystemSolution n τ γ u (z₁ n) (z₂ n)) :
    TendstoUniformlyOn z₁ y atTop (Set.Icc 0 T) ∧
      TendstoUniformlyOn z₂ (fun t => y t ^ 2) atTop (Set.Icc 0 T)

/-- **Mean-square convergence to the mean-field limit** (Armbruster and Beck,
Proposition 2). With `u n` nodes infected at time `0`, the infected fraction of
the stochastic SIS epidemic on the complete graph converges to the mean-field
solution uniformly in mean square on every finite interval `[0, T]`:
`sup_{t ≤ T} E[|iₙ(t) - y(t)|²] → 0` as `n → ∞`.

Source: B. Armbruster and E. Beck, "An elementary proof of convergence to the
mean-field equations for an epidemic model", IMA J. Appl. Math. 82(1) (2017),
152-157, Proposition 2 (Section 3 of arXiv:1501.03250). -/
theorem_wanted tendsto_meanSquare_zero (τ γ u : ℝ) (T : ℝ≥0) (hτ : 0 ≤ τ)
    (hγ : 0 ≤ γ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (y : ℝ → ℝ)
    (hy : IsMeanFieldSolution τ γ u y) (S₀ : ∀ n : ℕ, Finset (Fin n))
    (hS₀ : ∀ n : ℕ, ((S₀ n).card : ℝ) = u * n)
    (hQ : ∀ n : ℕ, IsRateMatrix (completeSISRateMatrix n τ γ)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
      ∫ ω, (infectedFraction n τ γ (S₀ n) ω t - y (t : ℝ)) ^ 2
        ∂(ctmcInputMeasure (hQ n)) < ε

end WantedExt.Biology.Epidemiology.CompleteGraphSISMeanFieldWanted
