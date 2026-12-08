/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.PoissonNetworkSIR
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Poisson network SIR as a reparametrized classical SIR model

An SIR epidemic spreads on a configuration-model random graph with Poisson degree
distribution of mean `μ`, per-edge transmission rate `β` and recovery rate `γ`. The
limiting proportions satisfy the closed susceptible equation with `b̃ = μ * β`,
`c̃ = β + γ`, initial infected size `ρ` and network reproduction number
`R̃ = μ * β / (β + γ)`, while the classical SIR model with rates `b`, `c` and initial
infected size `d` has the same structure with `R₀ = b / c`.

Proposition 1 of Wairimu, Gothard and Rempała states that the two closed susceptible
right-hand sides agree on `(0, 1]` iff `b = μ * β`, `d = ρ` and `c = β + γ`; then the
susceptible trajectories agree, `R₀ = R̃`, and the network infected compartment satisfies
`İ = -Ṡ - c * (1 - R₀ / μ) * I`. With `b` and `c` held fixed, the recovery factor
`1 - R₀ / μ` tends to `1` as the mean degree grows, so the classical SIR model is the
dense-network limit.

The statement below uses the positivity and initial-condition hypotheses of
`Domains.Biology.Epidemiology.PoissonNetworkSIR.reparametrization_iff`; the paper's
`R₀ < μ` follows from `γ > 0` when the parameters match.

Sources: J. K. Wairimu, A. Gothard and G. A. Rempała, "Poisson Network SIR Epidemic
Model", Afrika Matematika 36(3) (2025), 119, Theorem 1 and Proposition 1,
<https://doi.org/10.1007/s13370-025-01339-0> (preprint arXiv:2501.00187,
<https://arxiv.org/abs/2501.00187>).
-/

@[expose] public section

open Filter Set

namespace WantedExt.Biology.PoissonNetworkSIRWanted

open Domains.Biology.Epidemiology.PoissonNetworkSIR
open MathlibExt.Biology.Epidemiology

/-- **Poisson network SIR reparametrization (Wairimu, Gothard and Rempała, Proposition 1).**
With positive rates `b`, `c`, `β`, `γ` and mean degree `μ > 0`, a classical solution
starting at `(1, d, 0)` satisfies the closed susceptible equation, whose right-hand side
equals that of the Poisson-network model on `(0, 1]` iff `b = μ * β`, `d = ρ` and
`c = β + γ`. In the matched case the susceptible trajectories agree, `b / c` is the
network reproduction number and is less than `μ`, and the infected equation uses recovery
rate `c * (1 - (b / c) / μ)`. With `b` and `c` fixed, that recovery factor tends to `1`
as the degree grows.

Source: Wairimu, Gothard and Rempała (2025), Proposition 1 and the paragraph after it. -/
public theorem_wanted poisson_network_reparametrization
    {b c d μ β γ ρ : ℝ} {S I R Sn In Rn : ℝ → ℝ}
    (hClassical : SIR.IsSolution b c 1 S I R)
    (hNetwork : IsSolution μ β γ ρ Sn In Rn)
    (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : S 0 = 1) (hI₀ : I 0 = d) (hR₀ : R 0 = 0) :
    (∀ t, 0 ≤ t → HasDerivAt S (susceptibleRhs b c d (S t)) t) ∧
    (EqOn (susceptibleRhs b c d) (susceptibleRhs (μ * β) (β + γ) ρ) (Ioc 0 1) ↔
      b = μ * β ∧ d = ρ ∧ c = β + γ ∧ EqOn S Sn (Ici 0) ∧
      b / c = reproductionNumber μ β γ ∧ b / c < μ ∧
      γ = c * (1 - (b / c) / μ) ∧
      ∀ t, 0 ≤ t →
        HasDerivAt In
          (-susceptibleRhs (μ * β) (β + γ) ρ (Sn t)
            - c * (1 - (b / c) / μ) * In t) t) ∧
    Tendsto (fun m : ℝ => 1 - (b / c) / m) atTop (nhds 1)

end WantedExt.Biology.PoissonNetworkSIRWanted
