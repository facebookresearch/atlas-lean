/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Rosenzweig–MacArthur model: paradox of enrichment and Cheng's unique limit cycle

Prey `S` with logistic growth rate `γ` and carrying capacity `K`, and predators `x` with Holling
type II (Monod) functional response, maximal rate `m`, half-saturation constant `a`, yield `y`
and death rate `D₀` (all positive): `S' = γ S (1 - S / K) - (m / y) x S / (a + S)` and
`x' = x (m S / (a + S) - D₀)`. With `b = m / D₀` and, for `b > 1`, `λ = a / (b - 1)`:
(i) if `b ≤ 1` or `K ≤ λ`, the predator-free equilibrium `(K, 0)` attracts every solution with
`S(0), x(0) > 0`; (ii) if `λ < K ≤ a + 2λ`, the coexistence equilibrium `(λ, x*)` with
`x* = (γ y / m) (1 - λ / K) (a + λ)` attracts every such solution; (iii) if `K > a + 2λ`,
`(λ, x*)` is unstable and there is exactly one limit cycle, which is stable (Cheng 1981,
Theorem 1). Raising `K` past `K_H = a + 2λ` destabilizes the equilibrium: Rosenzweig's paradox
of enrichment.

`Domains.Biology.Ecology.RosenzweigMacArthur` defines the parameters, the vector field, its
solutions on `[0, ∞)`, `λ` and `(λ, x*)`, and proves case (i) (`Params.tendsto_preyOnly`).
Recorded here: cases (ii) and (iii) for solutions on `[0, ∞)` with positive initial densities. In
case (iii), Cheng's Theorem 1 is stated as existence, uniqueness and stability of the limit
cycle: a nonconstant periodic solution exists; every nonconstant periodic solution has its orbit;
and the orbit is stable, in that every positive solution starting close enough to it approaches
it (distance to the orbit tends to `0`). Global attraction of every positive solution other than
the equilibrium is not claimed.

Sources: K.-S. Cheng, "Uniqueness of a limit cycle for a predator-prey system", SIAM J. Math.
Anal. 12 (1981) 541–548, doi:10.1137/0512047, Theorem 1 and §1; M. L. Rosenzweig, "Paradox of
enrichment: destabilization of exploitation ecosystems in ecological time", Science 171 (1971)
385–387, doi:10.1126/science.171.3969.385; M. L. Rosenzweig and R. H. MacArthur, "Graphical
representation and stability conditions of predator-prey interactions", Am. Nat. 97 (1963)
209–223, doi:10.1086/282272.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.RosenzweigMacArthur
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace WantedExt.Biology.Ecology.RosenzweigMacArthurWanted

open Filter Topology Metric
open Domains.Biology.Ecology.RosenzweigMacArthur (Params)

namespace Params

variable (p : Params)

/-- **Case (ii): stable coexistence below the Hopf threshold.** For positive parameters with
`m > D₀` and `λ < K ≤ a + 2λ`, the coexistence equilibrium `(λ, x*)` has both coordinates positive
and every solution on `[0, ∞)` with `S(0) > 0` and `x(0) > 0` converges to it.

Source: Cheng (1981), §1. -/
public theorem_wanted tendsto_coexistenceEq (hm : p.D₀ < p.m) (h₁ : p.lam < p.K)
    (h₂ : p.K ≤ p.a + 2 * p.lam) :
    0 < p.coexistenceEq.1 ∧ 0 < p.coexistenceEq.2 ∧
      ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
        Tendsto z atTop (𝓝 p.coexistenceEq)

/-- **Case (iii): paradox of enrichment and Cheng's unique limit cycle.** For positive parameters
with `m > D₀` and `K > a + 2λ`,
(1) the coexistence equilibrium `(λ, x*)` has both coordinates positive and is Lyapunov unstable:
there is `ε > 0` such that for every `δ > 0` some solution on `[0, ∞)` with positive initial
densities starts within `δ` of it and is at distance at least `ε` at some time `t ≥ 0`;
(2) existence: there is a nonconstant periodic solution `c` with positive coordinates and period
`T > 0` (`c (t + T) = c t` for all `t ≥ 0`, and `c t ≠ c 0` for some `t ≥ 0`); (3) uniqueness:
every nonconstant periodic solution with positive initial densities has the same orbit
`{c t | t ≥ 0}`; (4) stability: there is `δ > 0` such that every solution with positive initial
densities whose initial point is within distance `δ` of this orbit approaches it, i.e. its
distance to the orbit tends to `0`.

Source: Cheng (1981), Theorem 1. -/
public theorem_wanted unique_limit_cycle (hm : p.D₀ < p.m) (hK : p.a + 2 * p.lam < p.K) :
    0 < p.coexistenceEq.1 ∧ 0 < p.coexistenceEq.2 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ z : ℝ → ℝ × ℝ, p.IsSolution z ∧ 0 < (z 0).1 ∧
        0 < (z 0).2 ∧ dist (z 0) p.coexistenceEq < δ ∧
          ∃ t : ℝ, 0 ≤ t ∧ ε ≤ dist (z t) p.coexistenceEq) ∧
      ∃ c : ℝ → ℝ × ℝ, ∃ T : ℝ, 0 < T ∧ p.IsSolution c ∧ 0 < (c 0).1 ∧ 0 < (c 0).2 ∧
        (∀ t, 0 ≤ t → c (t + T) = c t) ∧ (∃ t, 0 ≤ t ∧ c t ≠ c 0) ∧
        (∀ w : ℝ → ℝ × ℝ, ∀ T' : ℝ, 0 < T' → p.IsSolution w → 0 < (w 0).1 → 0 < (w 0).2 →
          (∀ t, 0 ≤ t → w (t + T') = w t) → (∃ t, 0 ≤ t ∧ w t ≠ w 0) →
          w '' Set.Ici 0 = c '' Set.Ici 0) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → ℝ × ℝ, p.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
          infDist (z 0) (c '' Set.Ici 0) < δ →
          Tendsto (fun t => infDist (z t) (c '' Set.Ici 0)) atTop (𝓝 0)

end Params

end WantedExt.Biology.Ecology.RosenzweigMacArthurWanted
