/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Graph.MinCostFlow
public import Mathlib.Order.Bounds.Defs

/-! # Reduced-cost optimality certificates for minimum-cost flow -/

namespace MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow

open Matrix

/-- **Reduced-cost optimality certificate for minimum-cost flow.** In a finite directed
network with real costs and lower and upper bounds, a feasible flow admitting nonnegative
reduced costs on every positive-capacity residual arc has minimum cost among all flows
with the prescribed balances. Balances use the net-inflow convention of `incidenceMatrix`.
Forward residual arcs have capacity `u - f` and cost `c`; reverse residual arcs have
capacity `f - l` and cost `-c`, retaining the original arc identities.

If no directed residual cycle has negative cost, such a potential exists and its value
at each vertex is the least cost of a walk from an added source. In the augmented network,
`none` is the source, `some v` is an original vertex, and `Sum.inr v` is a zero-cost arc
from the source to `v`. The cycle hypothesis includes one-arc loops.

A. Schrijver, *A Course in Combinatorial Optimization* (2017), §4.6, Proposition 4,
and §1.3, Theorems 1.9–1.10,
https://homepages.cwi.nl/~lex/files/dict.pdf. -/
public theorem_wanted reducedCostOptimalityCertificate
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) (l u f c : E → ℝ) (b : V → ℝ)
    (hf : l ≤ f ∧ f ≤ u ∧ (incidenceMatrix tail head) *ᵥ f = b) :
    (∀ π : V → ℝ, IsResidualPotential tail head l u f c π →
      ∀ g : E → ℝ, l ≤ g ∧ g ≤ u ∧ (incidenceMatrix tail head) *ᵥ g = b →
        c ⬝ᵥ f ≤ c ⬝ᵥ g) ∧
    ((∀ v (p : List (ResidualArc l u f)),
      IsElementaryCycle (ResidualArc.tail tail head) (ResidualArc.head tail head) v p →
        0 ≤ (p.map (ResidualArc.cost c)).sum) →
      let tail₀ : ResidualArc l u f ⊕ V → Option V :=
        Sum.elim (fun a => some (a.tail tail head)) (fun _ => none)
      let head₀ : ResidualArc l u f ⊕ V → Option V :=
        Sum.elim (fun a => some (a.head tail head)) some
      let cost₀ : ResidualArc l u f ⊕ V → ℝ :=
        Sum.elim (ResidualArc.cost c) (fun _ => 0)
      ∃ π : V → ℝ, IsResidualPotential tail head l u f c π ∧
        ∀ v : V, IsLeast
          {r : ℝ | ∃ p : List (ResidualArc l u f ⊕ V),
            IsArcWalk tail₀ head₀ none (some v) p ∧ (p.map cost₀).sum = r}
          (π v))

end MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow
