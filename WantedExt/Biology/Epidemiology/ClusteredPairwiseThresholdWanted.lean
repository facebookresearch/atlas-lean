/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.PlanarFlowStability

/-!
# Fast-variable epidemic threshold on clustered regular networks

Barnard, Berthouze, Simon and Kiss close the pairwise SIR model on a regular network of degree
`n` with Keeling's clustered closure, in which `φ` is the global clustering coefficient. In the
early epidemic, where the number of susceptible nodes is close to the population size, they
approximate the ratios `α = [SI]/[I]` (susceptible neighbours per infected node) and
`δ = [II]/[I]` by a planar system (their Equations (4.11)–(4.12)) whose quasi-equilibrium value
`α*` gives the growth-rate-based epidemic threshold `R = τα*/γ`. This file states that system,
the region `D` in which it lives, the cubic whose root is `α*`, and the source's results on the
steady state.

Source: R. C. Barnard, L. Berthouze, P. L. Simon, I. Z. Kiss, "Epidemic threshold in pairwise
models for clustered networks: closures and fast correlations", Journal of Mathematical Biology
79(3) (2019) 823–860, https://doi.org/10.1007/s00285-019-01380-1, Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ClusteredPairwiseThresholdWanted

open Filter Asymptotics
open scoped Topology
open MathlibExt.Analysis.ODE.PlanarFlowStability

/-- The fast-variable system of the pairwise SIR model with Keeling's clustered closure on a
regular network of degree `n`, with per-link transmission rate `τ`, recovery rate `γ` and global
clustering coefficient `φ` (Barnard, Berthouze, Simon and Kiss 2019, Equations (4.11)–(4.12)). At
`p = (α, δ)`, with `ξ = (n - 1)/n`, it is the vector `(α', δ')` with
`α' = -τα + τξn(1 - φ)α + τξφα² - τξ(1/n)φα²δ - τα²` and
`δ' = 2τα - γδ + 2τξ(1/n)φα²δ - ταδ`. -/
noncomputable def field (n : ℕ) (τ γ φ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let ξ : ℝ := ((n : ℝ) - 1) / n
  (-τ * p.1 + τ * ξ * n * (1 - φ) * p.1 + τ * ξ * φ * p.1 ^ 2
      - τ * ξ * (1 / n) * φ * p.1 ^ 2 * p.2 - τ * p.1 ^ 2,
    2 * τ * p.1 - γ * p.2 + 2 * τ * ξ * (1 / n) * φ * p.1 ^ 2 * p.2 - τ * p.1 * p.2)

/-- The region `D = {(α, δ) : 0 ≤ α ≤ n, 0 ≤ δ ≤ n - α}` of biologically meaningful values of the
fast variables `α = [SI]/[I]` and `δ = [II]/[I]` on a regular network of degree `n`
(Barnard, Berthouze, Simon and Kiss 2019, Section 4, "Global stability of the steady
state"). -/
def domain (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n - p.1}

/-- The threshold cubic in `α` of Barnard, Berthouze, Simon and Kiss (2019, Equation (4.21)), for
degree `n`, rates `τ`, `γ` and clustering coefficient `φ`: with `ξ = (n - 1)/n`, its value at `α`
is
`2τξφ(1 - ξφ)α³ + (τξnφ - 2τξ²nφ(1 - φ) - τn)α² + (-n(τ + γ) + τξn²(1 - φ) + γξnφ)α
+ γξn²(1 - φ) - γn`. -/
noncomputable def thresholdCubic (n : ℕ) (τ γ φ α : ℝ) : ℝ :=
  let ξ : ℝ := ((n : ℝ) - 1) / n
  2 * τ * ξ * φ * (1 - ξ * φ) * α ^ 3
    + (τ * ξ * n * φ - 2 * τ * ξ ^ 2 * n * φ * (1 - φ) - τ * n) * α ^ 2
    + (-(n : ℝ) * (τ + γ) + τ * ξ * n ^ 2 * (1 - φ) + γ * ξ * n * φ) * α
    + (γ * ξ * n ^ 2 * (1 - φ) - γ * n)

/-- **Fast-variable epidemic threshold on clustered regular networks.** Let `n ≥ 2` be the degree
of the regular network (the global clustering coefficient `φ`, the fraction of closed triples, is
defined only when the network has triples, that is when `n ≥ 2`), and let the per-link
transmission rate `τ` and the recovery rate `γ` be positive. Consider the fast-variable system
`(α, δ)' = field n τ γ φ (α, δ)`, where, with `ξ = (n - 1)/n`,
`α' = -τα + τξn(1 - φ)α + τξφα² - τξ(1/n)φα²δ - τα²` and
`δ' = 2τα - γδ + 2τξ(1/n)φα²δ - ταδ`, on the region
`D = {(α, δ) : 0 ≤ α ≤ n, 0 ≤ δ ≤ n - α}`. Then:

1. Without clustering (`φ = 0`), the steady states of the system in the whole plane are exactly
   `(0, 0)` and `(n - 2, 2τ(n - 2)/(γ + τ(n - 2)))`, so the source's threshold `R = τα*/γ` at
   `α* = n - 2` is `τ(n - 2)/γ`.
2. There is a choice `φ ↦ (α*(φ), δ*(φ))` such that, for every `φ` with
   `0 ≤ φ < (n - 2)/(n - 1)`:
   * `(α*, δ*)` lies in `D`, has `α* > 0` and is a steady state, and it is the only steady state
     in `D` with positive first coordinate (points of `D` with `α = 0` are not considered);
   * `α*` is a root of the cubic
     `2τξφ(1 - ξφ)α³ + (τξnφ - 2τξ²nφ(1 - φ) - τn)α² + (-n(τ + γ) + τξn²(1 - φ) + γξnφ)α
     + γξn²(1 - φ) - γn`, and its only root `α` with `0 ≤ α ≤ n`;
   * if `φ > 0`, then `α* < n - 2`: clustering lowers `α*`, so the threshold `τα*/γ` lies below
     its unclustered value `τ(n - 2)/γ`;
   * if moreover `φ < 2n/(3(n - 1))` or `n < 6`, then `(α*, δ*)` is globally asymptotically
     stable on the part `{(α, δ) ∈ D : α > 0}` of `D` (in the sense of
     `MathlibExt.Analysis.ODE.PlanarFlowStability.IsGloballyAsymptoticallyStable`: it is Lyapunov
     stable for solutions that stay in that set, every point of that set starts a solution on
     `[0, ∞)` that stays in it, and every solution on `[0, ∞)` that stays in it tends to
     `(α*, δ*)`). The alternative `n < 6` is the source's remark that the bound
     `2n/(3(n - 1))` then exceeds `(n - 2)/(n - 1)`.

   Moreover `α*(φ) = (n - 2) + O(φ)` as `φ → 0⁺`.
3. For larger clustering, `(n - 2)/(n - 1) < φ < 1`, the disease dies out: along every solution
   on `[0, ∞)` that starts in `D`, `α(t) → 0`, so the threshold quantity `τα(t)/γ` tends to `0`.

Here a solution on `[0, ∞)` is a curve with the given derivative (one-sided at `0`) at every
`t ≥ 0`. The source derives the steady state, the cubic and the expansion of `α*` in powers of
`φ` (Equations (4.18)–(4.27)), proves uniqueness from the nullclines under
`φ < (n - 2)/(n - 1)` (its condition (4.15)) and global stability from the Bendixson criterion
with the Dulac factor `1/α`, citing Trapman (2007) for local stability. It does not prove that
the cubic has no other root in `[0, n]` (it says the root is chosen by `0 ≤ α ≤ n`), it asserts
without proof that the disease dies out for `φ > (n - 2)/(n - 1)`, and it shows that clustering
lowers the threshold only to first order in `φ` (Equations (4.28)–(4.29)) and numerically
(Fig. 5).

Source: R. C. Barnard, L. Berthouze, P. L. Simon, I. Z. Kiss, "Epidemic threshold in pairwise
models for clustered networks: closures and fast correlations", Journal of Mathematical Biology
79(3) (2019) 823–860, https://doi.org/10.1007/s00285-019-01380-1, Section 4 (Equations
(4.11)–(4.29) and the subsection "Global stability of the steady state"). -/
public theorem_wanted fast_variable_epidemic_threshold (n : ℕ) (hn : 2 ≤ n) (τ γ : ℝ)
    (hτ : 0 < τ) (hγ : 0 < γ) :
    {p : ℝ × ℝ | field n τ γ 0 p = 0} =
        {(0, 0), ((n : ℝ) - 2, 2 * τ * ((n : ℝ) - 2) / (γ + τ * ((n : ℝ) - 2)))} ∧
      (∃ e : ℝ → ℝ × ℝ,
        (∀ φ : ℝ, 0 ≤ φ → φ < ((n : ℝ) - 2) / ((n : ℝ) - 1) →
          e φ ∈ domain n ∧ 0 < (e φ).1 ∧ field n τ γ φ (e φ) = 0 ∧
          (∀ q ∈ domain n, 0 < q.1 → field n τ γ φ q = 0 → q = e φ) ∧
          thresholdCubic n τ γ φ (e φ).1 = 0 ∧
          (∀ a : ℝ, 0 ≤ a → a ≤ n → thresholdCubic n τ γ φ a = 0 → a = (e φ).1) ∧
          (0 < φ → (e φ).1 < (n : ℝ) - 2) ∧
          ((φ < 2 * (n : ℝ) / (3 * ((n : ℝ) - 1)) ∨ n < 6) →
            IsGloballyAsymptoticallyStable (field n τ γ φ) {q ∈ domain n | 0 < q.1} (e φ))) ∧
        (fun φ => (e φ).1 - ((n : ℝ) - 2)) =O[𝓝[≥] (0 : ℝ)] fun φ => φ) ∧
      ∀ φ : ℝ, ((n : ℝ) - 2) / ((n : ℝ) - 1) < φ → φ < 1 →
        ∀ x : ℝ → ℝ × ℝ, IsIntegralCurveOn x (fun _ => field n τ γ φ) (Set.Ici 0) →
          x 0 ∈ domain n → Tendsto (fun t => (x t).1) atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.ClusteredPairwiseThresholdWanted
