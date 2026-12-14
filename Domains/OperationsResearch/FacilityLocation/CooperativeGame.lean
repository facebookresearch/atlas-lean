/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset

/-!
# The cooperative facility location game

A facility location instance has nonnegative opening costs for its facilities and nonnegative
connection costs between facilities and agents. It is metric when the connection costs are the
facility–agent distances of a pseudometric on facilities and agents together. With finitely many
facilities, at least one of them, the cost of a nonempty coalition `S` of agents is the least cost
of opening a nonempty set `F` of facilities and connecting every agent of `S` to a nearest
facility of `F`; the empty coalition costs `0`. On a finite agent type these costs form the
facility location cost-sharing game, a `CoopGame` whose worths are costs, the convention of
`MathlibExt.GameTheory.ApproximateCore`.

## References

* Michel X. Goemans and Martin Skutella, "Cooperative facility location games", *Journal of
  Algorithms* 50 (2004), 194–214: §1.1, p. 195; §1.2, pp. 195–196; §1.6, p. 198; §2, (2)–(3),
  p. 199, and the definition of `OPT(S)`, p. 200.
* Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
  University Press (2007): §15.1, Definition 15.1, p. 386; §15.4.1, p. 395.
-/

@[expose] public section

namespace Domains.OperationsResearch.FacilityLocation

open Finset
open MathlibExt.GameTheory.ShapleyValue

/-- **Facility location instance.** Each facility $i$ of type `Facility` has a real opening cost
$f_i \ge 0$, and each facility $i$ and agent $j$ of type `Agent` have a real connection cost
$d(i, j) \ge 0$, the cost of connecting $j$ to $i$.

Source: Michel X. Goemans and Martin Skutella, "Cooperative facility location games", *Journal of
Algorithms* 50 (2004) (§1.1, p. 195). -/
structure Instance (Facility Agent : Type*) where
  openingCost : Facility → ℝ
  connectionCost : Facility → Agent → ℝ
  openingCost_nonneg : ∀ i, 0 ≤ openingCost i
  connectionCost_nonneg : ∀ i j, 0 ≤ connectionCost i j

namespace Instance

variable {Facility Agent : Type*}

/-- **Metric facility location instance.** The connection costs extend to a pseudometric on
facilities and agents together: some real function $\delta$ on `Facility ⊕ Agent` vanishes on the
diagonal, is symmetric and satisfies the triangle inequality, and $\delta(i, j) = d(i, j)$ for
every facility $i$ and agent $j$. Distinct points may be at distance zero, as Jain and Mahdian's
reading of the metric condition, that the distances "are symmetric and obey the triangle
inequality", allows.

Source: Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
University Press (2007) (Definition 15.1, p. 386); Michel X. Goemans and Martin Skutella,
"Cooperative facility location games", *Journal of Algorithms* 50 (2004) (§1.6, p. 198). -/
def IsMetric (P : Instance Facility Agent) : Prop :=
  ∃ δ : Facility ⊕ Agent → Facility ⊕ Agent → ℝ, (∀ x, δ x x = 0) ∧ (∀ x y, δ x y = δ y x) ∧
    (∀ x y z, δ x z ≤ δ x y + δ y z) ∧
    ∀ i j, δ (Sum.inl i) (Sum.inr j) = P.connectionCost i j

/-- **Cost of a coalition** in the facility location game. With finitely many facilities, at
least one of them, the cost $c(S)$ of a nonempty finite set $S$ of agents is the least value, over
nonempty sets $F$ of facilities, of $\sum_{i \in F} f_i + \sum_{j \in S} \min_{i \in F} d(i, j)$:
the cost of opening the facilities of $F$ and connecting every agent of $S$ to a nearest facility
of $F$. The empty coalition has cost $c(\emptyset) = 0$.

Source: Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
University Press (2007) (Definition 15.1, p. 386, and §15.4.1, p. 395, for $c(\emptyset) = 0$);
Michel X. Goemans and Martin Skutella, "Cooperative facility location games", *Journal of
Algorithms* 50 (2004) (§2, (2)–(3), p. 199, and the definition of `OPT(S)`, p. 200). -/
noncomputable def coalitionCost [Fintype Facility] [Nonempty Facility]
    (P : Instance Facility Agent) (S : Finset Agent) : ℝ :=
  if S.Nonempty then
    (univ : Finset {F : Finset Facility // F.Nonempty}).inf'
      ⟨⟨univ, univ_nonempty⟩, mem_univ _⟩
      fun F => (∑ i ∈ F.1, P.openingCost i) +
        ∑ j ∈ S, F.1.inf' F.2 fun i => P.connectionCost i j
  else 0

/-- **The facility location cost-sharing game.** With finitely many facilities, at least one of
them, and finitely many agents, the game assigns to each coalition of agents its cost
`coalitionCost`, read as a `CoopGame` whose worths are costs (the convention of
`MathlibExt.GameTheory.ApproximateCore`); the empty coalition has worth `0`.

Source: Kamal Jain and Mohammad Mahdian, "Cost Sharing", in *Algorithmic Game Theory*, Cambridge
University Press (2007) (Definition 15.1, p. 386, and §15.4.1, p. 395); Michel X. Goemans and
Martin Skutella, "Cooperative facility location games", *Journal of Algorithms* 50 (2004) (§1.2,
pp. 195–196). -/
noncomputable def costGame [Fintype Facility] [Nonempty Facility] [Fintype Agent]
    (P : Instance Facility Agent) : CoopGame Agent where
  charFun S := by
    classical
    exact P.coalitionCost (univ.filter (· ∈ S))
  empty := by
    simp [coalitionCost]

end Instance

end Domains.OperationsResearch.FacilityLocation
