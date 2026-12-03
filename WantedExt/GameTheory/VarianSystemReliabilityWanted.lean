/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import MathlibExt.GameTheory.StrategicGame

/-!
# Wanted: Varian's system reliability games

Agents choose protection efforts against a common system failure. Each agent
`i` picks an effort `x i ≥ 0` at unit cost `c i > 0` and earns a benefit
`v i > 0` when the system works. The system works with probability
`P (agg x)`, where `P` is nondecreasing with values in `[0, 1]` and `agg` is
one of three aggregation technologies: total effort (`∑ i, x i`), weakest
link (`min i, x i`), or best shot (`max i, x i`). Agent `i` hence minimizes
the expected cost `v i * (1 - P (agg x)) + c i * x i`, and the game below is
the corresponding `StrategicGame` with payoff the negated cost. The
stand-alone optimum `x̄ i` is agent `i`'s cost-minimizing effort when it
alone determines the aggregate.

The player type is finite and nonempty (the source's sums, minima and maxima
over agents need this); minima and maxima need at least one agent. The
existence of a cost minimizer for the stand-alone optimum is likewise added:
the source's "best effort" presupposes it, and it can fail for a
discontinuous `P`.

## References

* Hal R. Varian, "System Reliability and Free Riding", Economics of
  Information Security, Springer, 2004.
* Ross Anderson, Tyler Moore, Shishir Nagaraja and Andy Ozment, "Incentives
  and Information Security", Algorithmic Game Theory, Cambridge University
  Press, 2007.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GameTheory.VarianSystemReliabilityWanted

/-- The three aggregation technologies of Varian's system reliability games:
total effort, weakest link, and best shot. -/
public inductive VarianAggregation : Type
  | totalEffort : VarianAggregation
  | weakestLink : VarianAggregation
  | bestShot : VarianAggregation

/-- A Varian aggregation technology as a function of the effort profile:
total effort is `∑ i, x i`, weakest link is `min i, x i`, and best shot is
`max i, x i`. Needs finitely many agents, at least one. -/
public noncomputable def VarianAggregation.eval {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : VarianAggregation) (x : ι → ℝ) : ℝ :=
  match a with
  | .totalEffort => ∑ i, x i
  | .weakestLink =>
      (Finset.univ.image x).min' ((Finset.univ_nonempty_iff.mpr inferInstance).image x)
  | .bestShot =>
      (Finset.univ.image x).max' ((Finset.univ_nonempty_iff.mpr inferInstance).image x)

/-- Parameters of a Varian system reliability game: the reliability function
`P`, the aggregation technology `agg`, and each agent's benefit `v i` and
unit cost `c i`, with the model's assumptions: `P` is nondecreasing with
values in `[0, 1]`, and benefits and unit costs are positive. The player
type is finite and nonempty (added: the source sums, minimizes and
maximizes over agents). -/
public structure VarianGameParams (ι : Type*) [Fintype ι] [Nonempty ι] where
  P : ℝ → ℝ
  hPmono : Monotone P
  hP01 : ∀ t, P t ∈ Set.Icc (0 : ℝ) 1
  agg : VarianAggregation
  v : ι → ℝ
  c : ι → ℝ
  hv : ∀ i, 0 < v i
  hc : ∀ i, 0 < c i

/-- Agent `i`'s expected cost in a Varian system reliability game:
`v i * (1 - P (agg x)) + c i * x i`, the expected loss from system failure
plus the cost of its own effort. -/
public noncomputable def varianCost {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : VarianGameParams ι) (i : ι) (x : ι → {t : ℝ // 0 ≤ t}) : ℝ :=
  G.v i * (1 - G.P (G.agg.eval fun j => (x j : ℝ))) + G.c i * (x i : ℝ)

/-- Agent `i`'s single-agent cost when it alone determines the aggregate:
`v i * (1 - P z) + c i * z` at own effort `z`. -/
public def varianSingleCost (P : ℝ → ℝ) (v c : ℝ) (z : {t : ℝ // 0 ≤ t}) : ℝ :=
  v * (1 - P (z : ℝ)) + c * (z : ℝ)

/-- **Agent `i`'s stand-alone optimum.** The effort `z ≥ 0` is optimal when it
minimizes agent `i`'s single-agent cost `v i * (1 - P z) + c i * z`, i.e. it
is `i`'s best effort if it alone determined the aggregate. -/
public def IsVarianStandaloneOptimum {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : VarianGameParams ι) (i : ι) (z : {t : ℝ // 0 ≤ t}) : Prop :=
  ∀ w, varianSingleCost G.P (G.v i) (G.c i) z ≤ varianSingleCost G.P (G.v i) (G.c i) w

/-- **Varian's system reliability model for the parameters `G` and agent `i`.**
The `game` is the `StrategicGame` in which each agent chooses an effort
`x ≥ 0` and payoffs are the negated expected costs (`payoff_eq`);
`standalone` is agent `i`'s stand-alone cost-minimizing effort
(`standalone_opt`). -/
public structure VarianReliabilityModel {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : VarianGameParams ι) (i : ι) where
  game : StrategicGame ι (fun _ => {t : ℝ // 0 ≤ t})
  payoff_eq : ∀ j x, game.payoff j x = -varianCost G j x
  standalone : {t : ℝ // 0 ≤ t}
  standalone_opt : IsVarianStandaloneOptimum G i standalone

/-- **Varian's system reliability game for the parameters `G`, with agent `i`'s
stand-alone optimum.** The game is the `StrategicGame` in which each agent
chooses an effort `x i ≥ 0` and agent `j`'s payoff is the negated expected
cost `-(v j * (1 - P (agg.eval x)) + c j * x j)`, where `agg.eval` is total
effort (`∑ k, x k`), weakest link (`min k, x k`) or best shot (`max k, x k`)
according to `G.agg`, so maximizing payoff is minimizing the source's cost.
Bundled with the game is agent `i`'s stand-alone optimum: the effort `z ≥ 0`
minimizing the single-agent cost `v i * (1 - P z) + c i * z`, i.e. its best
effort if it alone determined the aggregate. Its existence is hypothesized
(`hex`): the source's "best effort" presupposes it, and it can fail for a
discontinuous reliability function `P`. The player type is finite and
nonempty (added: the source sums, minimizes and maximizes over agents).

Source: Hal R. Varian, "System Reliability and Free Riding", Economics of
Information Security, Springer, 2004. -/
public def_wanted varianReliabilityGame {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : VarianGameParams ι) (i : ι)
    (hex : ∃ z : {t : ℝ // 0 ≤ t}, IsVarianStandaloneOptimum G i z) :
    VarianReliabilityModel G i

end MathlibExt.GameTheory.VarianSystemReliabilityWanted
