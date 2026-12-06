/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BondarevaShapley

@[expose] public section

namespace MathlibExt.GameTheory.ApproximateCoreWanted

open Finset
open MathlibExt.GameTheory.ShapleyValue
open MathlibExt.GameTheory.BondarevaShapleyWanted

/-- Predicates and their specifications for cost-sharing games on a finite agent type. -/
structure CostSharingGameDefinitions (Agent : Type*) [Fintype Agent] [DecidableEq Agent] where
  /-- Membership in the approximate core. -/
  gammaCore : CoopGame Agent → ℝ → (Agent → ℝ) → Prop
  /-- Approximate budget balance and absence of coalition overcharging. -/
  gammaCore_iff : ∀ (c : CoopGame Agent) (γ : ℝ) (α : Agent → ℝ),
    gammaCore c γ α ↔
      γ * c.charFun Set.univ ≤ ∑ j, α j ∧
        ∀ S : Finset Agent, (∑ j ∈ S, α j) ≤ c.charFun (S : Set Agent)
  /-- The ordinary cost core uses negated costs and shares in the worth-side convention. -/
  oneCore_iff : ∀ (c : CoopGame Agent) (α : Agent → ℝ),
    gammaCore c 1 α ↔ IsCoreAllocation (-c) (-α)
  /-- Balanced weights on nonempty coalitions, extended by zero at the empty coalition. -/
  balancedWeights : (Finset Agent → ℝ) → Prop
  /-- Nonnegative weights cover each agent with total weight one. -/
  balancedWeights_iff : ∀ w : Finset Agent → ℝ,
    balancedWeights w ↔
      w ∅ = 0 ∧ (∀ S, 0 ≤ w S) ∧
        ∀ j : Agent, ∑ S ∈ Finset.univ.filter (fun S => j ∈ S), w S = 1
  /-- Integral balanced weights. -/
  integralBalancedWeights : (Finset Agent → ℝ) → Prop
  /-- Integral balanced weights are balanced and take only the values zero and one. -/
  integralBalancedWeights_iff : ∀ w : Finset Agent → ℝ,
    integralBalancedWeights w ↔ balancedWeights w ∧ ∀ S, w S = 0 ∨ w S = 1

/-- **Cost-sharing games and their `γ`-approximate cores.** A cost-sharing game on a finite
agent type is the existing `CoopGame`, interpreted as a real cost function on every coalition;
its `empty` field gives `c(∅) = 0`. For arbitrary real `γ` and shares `α`, core membership means
that the total shares are at least `γ * c(A)` and that every coalition's shares are at most
its cost. The `1`-core is the ordinary core, expressed by `IsCoreAllocation (-c) (-α)` because
the prerequisite uses coalition worths rather than costs.

Balanced weights are nonnegative weights on nonempty coalitions whose sum over coalitions
containing each agent is one. Integral balanced weights additionally take only the values
zero and one. Here weights are extended by zero at the empty coalition; this changes neither
coverage nor weighted costs, since `c(∅) = 0`. No positivity condition is imposed on costs,
shares or `γ`, and the agent type may be empty.

Source: Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*,
Cambridge University Press (2007), §15.1, Definitions 15.3, 15.5 and 15.7, and §15.2.2. -/
def_wanted costSharingGameDefinitions (Agent : Type*) [Fintype Agent] [DecidableEq Agent] :
    CostSharingGameDefinitions Agent

end MathlibExt.GameTheory.ApproximateCoreWanted
