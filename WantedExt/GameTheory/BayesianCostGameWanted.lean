/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.BayesianGame
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

/-!
# Wanted: Bayesian cost game with independent finite types

A Bayesian cost game has finitely many players `ι` with finite type sets `Θ i`,
independent priors `π i` on `Θ i`, fixed action sets `S i` shared by all types, and
private costs `c i` depending on player `i`'s own type and the action profile. A
strategy of player `i` maps types to actions. A profile `σ` is a pure Bayes–Nash
equilibrium when every type of every player minimizes interim expected cost over its
action set. The social cost at a type profile `θ` and action profile `a` is the sum of
the players' costs. The defining clauses — the pointwise equilibrium characterization
and the social-cost equation — are stated together in `bayesianCostGame_spec`.

Priors are `PMF`s, which may give zero mass to some types; best responses are required
at every type, including zero-mass ones. Finiteness of the player set and `DecidableEq`
on players and types are the formalization's discreteness conditions, as in
`MathlibExt.GameTheory.BayesianGame`. When action sets are finite and every type has
positive marginal probability, this equilibrium agrees with
`MathlibExt.GameTheory.BayesianGame.IsBayesNash` for the product prior and negated costs.

## References

* Tim Roughgarden, *The Price of Anarchy in Games of Incomplete Information*,
  Proceedings of the 13th ACM Conference on Electronic Commerce (EC 2012), 2012.
* Vasilis Syrgkanis and Eva Tardos, *Composable and Efficient Mechanisms*,
  Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 2013.
-/

namespace MathlibExt.GameTheory.BayesianCostGameWanted

@[expose] public noncomputable section

open scoped BigOperators
open Finset

/-- **Bayesian cost game with independent finite types.** Finitely many players `ι`, each
with a finite type set `Θ i` and a fixed action set `S i` shared by all types. Types are
drawn independently from the `PMF` marginals `prior i`, which may assign zero mass to some
types. Player `i`'s real cost depends on its own type and the whole action profile. This is
the fixed-action, independent-type cost model of Roughgarden, §2.1. -/
public structure BayesianCostGame (ι : Type*) (Θ S : ι → Type*)
    [Fintype ι] [∀ i, Fintype (Θ i)] where
  /-- The marginal law of each player's type. -/
  prior : ∀ i, PMF (Θ i)
  /-- The cost of a player at its own type and a realized action profile. -/
  cost : ∀ i, Θ i → (∀ j, S j) → ℝ

namespace BayesianCostGame

/-- **Interim expected cost of a pure action.** At own type `t`, play action `a` while each
other player `j` uses `σ j` at its independently drawn type. Average the cost over these
other types with the product of their prior masses, keeping `t` fixed even when it has zero
prior mass. -/
public def interimCost {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [∀ i, Fintype (Θ i)] [DecidableEq ι] [∀ i, DecidableEq (Θ i)]
    (G : BayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i) (i : ι) (t : Θ i) (a : S i) : ℝ :=
  ∑ θ ∈ univ.filter (fun θ : ∀ j, Θ j ↦ θ i = t),
    (∏ j ∈ univ.erase i, G.prior j (θ j)).toReal *
      G.cost i t (Function.update (fun j ↦ σ j (θ j)) i a)

/-- **Ex-post social cost.** At type profile `θ` and action profile `a`, sum the cost of
each player at its realized type and the given action profile. -/
public def socialCost {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [∀ i, Fintype (Θ i)]
    (G : BayesianCostGame ι Θ S) (θ : ∀ i, Θ i) (a : ∀ i, S i) : ℝ :=
  ∑ i, G.cost i (θ i) a

/-- **Pure Bayes–Nash equilibrium.** A pure plan `σ` assigns an action to each type of each
player. It is an equilibrium when `σ i t` minimizes interim expected cost (`interimCost`)
over the entire fixed action set `S i` for every player `i` and every type `t`, including
types with zero prior mass. This is the independent, pure-strategy cost version of
Roughgarden, §2.1, equation (1); `bayesianCostGame_spec` states the pointwise form. -/
public def IsPureBayesNash {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [∀ i, Fintype (Θ i)] [DecidableEq ι] [∀ i, DecidableEq (Θ i)]
    (G : BayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i) : Prop :=
  ∀ (i : ι) (t : Θ i), IsMinOn (interimCost G σ i t) Set.univ (σ i t)

/-- **Bayesian cost game specification.** Let `G` be a Bayesian cost game with independent
finite types and `σ` a pure strategy profile. Then `σ` is a pure Bayes–Nash equilibrium
(`IsPureBayesNash`) if and only if every type of every player minimizes interim expected
cost (`interimCost`) over its fixed action set, and the social cost (`socialCost`) at any
type profile `θ` and action profile `a` is the sum of the players' costs. This is the
fixed-action, independent-type cost model of Roughgarden, §2.1, equation (1), with the
social objective of Syrgkanis and Tardos, §4 ("Incomplete Information Setting"). -/
public theorem_wanted bayesianCostGame_spec {ι : Type*} {Θ S : ι → Type*} [Fintype ι]
    [∀ i, Fintype (Θ i)] [DecidableEq ι] [∀ i, DecidableEq (Θ i)]
    (G : BayesianCostGame ι Θ S) (σ : ∀ i, Θ i → S i) :
    (IsPureBayesNash G σ ↔
      ∀ i (t : Θ i) (a : S i), interimCost G σ i t (σ i t) ≤ interimCost G σ i t a) ∧
      ∀ (θ : ∀ i, Θ i) (a : ∀ i, S i), socialCost G θ a = ∑ i, G.cost i (θ i) a

end BayesianCostGame

end

end MathlibExt.GameTheory.BayesianCostGameWanted
