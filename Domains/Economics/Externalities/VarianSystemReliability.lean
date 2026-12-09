/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

/-!
# Varian's system reliability games

Agents choose protection efforts against a common system failure (Varian, §2). Agent `i` picks
an effort `x i ≥ 0` at unit cost `c i > 0` and receives the benefit `v i > 0` when the system
works. The system works with probability `P (agg x)`, where `P` is nondecreasing with values in
`[0, 1]` and `agg` is one of three aggregation technologies: total effort (`∑ i, x i`), weakest
link (`min i, x i`) or best shot (`max i, x i`). Agent `i` minimizes the expected cost
`v i * (1 - P (agg x)) + c i * x i`; Varian writes the payoff as
`P (agg x) * v i - c i * x i`, which differs from the negated cost by the constant `v i`. Its
stand-alone optimum `x̄ i` (§3.1) is an effort that minimizes this cost when the agent alone
determines the aggregate.

## Main definitions

* `Aggregation` and `Aggregation.eval`: the three aggregation technologies.
* `Params`: the reliability function, the technology, and the benefits and unit costs.
* `cost`: an agent's expected cost.
* `game`: the system reliability game as a `StrategicGame` with payoff the negated cost.
* `IsStandaloneOptimum`: the stand-alone optimum of an agent.

## Conventions

The player type is finite and nonempty, as the minima and maxima over agents need. Efforts are
nonnegative reals (`ℝ≥0`).

## References

* H. R. Varian, "System Reliability and Free Riding", in *Economics of Information Security*,
  Springer, 2004, §2 (the model) and §3.1 (the stand-alone optimum).
-/

@[expose] public section

open MathlibExt.GameTheory
open scoped NNReal

namespace MathlibExt.Economics.SystemReliability

/-- **Aggregation technologies.** The three ways the agents' efforts determine system
reliability in Varian's model: total effort, weakest link and best shot (Varian, §2). -/
inductive Aggregation : Type
  | totalEffort
  | weakestLink
  | bestShot

/-- **Aggregate effort.** For a finite nonempty set of agents and an effort profile `x`, the
aggregate effort is `∑ i, x i` for total effort, `min i, x i` for weakest link and
`max i, x i` for best shot (Varian, §2). -/
noncomputable def Aggregation.eval {ι : Type*} [Fintype ι] [Nonempty ι] (a : Aggregation)
    (x : ι → ℝ) : ℝ :=
  match a with
  | .totalEffort => ∑ i, x i
  | .weakestLink => Finset.univ.inf' Finset.univ_nonempty x
  | .bestShot => Finset.univ.sup' Finset.univ_nonempty x

/-- **Parameters of a system reliability game.** The reliability function `P`, nondecreasing
with values in `[0, 1]`; the aggregation technology `agg`; and each agent's benefit `v i > 0`
and unit cost of effort `c i > 0` (Varian, §2). -/
structure Params (ι : Type*) where
  /-- The reliability function: the system works with probability `P` of the aggregate. -/
  P : ℝ → ℝ
  monotone_P : Monotone P
  P_mem_Icc : ∀ t, P t ∈ Set.Icc (0 : ℝ) 1
  /-- The aggregation technology. -/
  agg : Aggregation
  /-- The benefit of each agent when the system works. -/
  v : ι → ℝ
  /-- The unit cost of effort of each agent. -/
  c : ι → ℝ
  v_pos : ∀ i, 0 < v i
  c_pos : ∀ i, 0 < c i

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Expected cost in a system reliability game.** Agent `i`'s expected cost at the effort
profile `x` is `v i * (1 - P (agg x)) + c i * x i`: its expected loss from a system failure
plus the cost of its own effort (Varian, §2). -/
noncomputable def cost (G : Params ι) (i : ι) (x : ι → ℝ≥0) : ℝ :=
  G.v i * (1 - G.P (G.agg.eval fun j => (x j : ℝ))) + G.c i * x i

/-- **Varian's system reliability game.** Each agent `i` of a finite nonempty set chooses an
effort `x i ≥ 0`, and its payoff is the negated expected cost
`-(v i * (1 - P (agg x)) + c i * x i)`, where `agg x` is `∑ j, x j` (total effort),
`min j, x j` (weakest link) or `max j, x j` (best shot) according to `G.agg`, and `P` is
nondecreasing with values in `[0, 1]`, benefits `v i` and unit costs `c i` positive. Maximizing
payoff is minimizing the source's expected cost (Varian, §2). -/
noncomputable def game (G : Params ι) : StrategicGame ι (fun _ => ℝ≥0) where
  payoff i x := -cost G i x
  strategy_nonempty _ := ⟨0⟩

/-- **Stand-alone optimum.** An effort `z ≥ 0` is a stand-alone optimum of agent `i` when it
minimizes `v i * (1 - P z) + c i * z` over all efforts `z ≥ 0`: it is agent `i`'s best effort if
it alone determined the aggregate (Varian, §3.1, the effort `x̄ i`). -/
def IsStandaloneOptimum (G : Params ι) (i : ι) (z : ℝ≥0) : Prop :=
  ∀ w : ℝ≥0, G.v i * (1 - G.P z) + G.c i * z ≤ G.v i * (1 - G.P w) + G.c i * w

end MathlibExt.Economics.SystemReliability
