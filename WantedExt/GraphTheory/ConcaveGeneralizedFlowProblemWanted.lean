/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Order.WithTop

/-!
# Concave generalized flow problem

A finite directed network where each arc carries flow within capacities and a
concave gain function maps entering flow to leaving flow (possibly `-∞`), each
node has a demand, and pseudoflows are scored by nodal excess: the sink
formulation maximizes the sink's excess, the symmetric formulation minimizes
the penalty-weighted excess discrepancy.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted

structure ConcaveGeneralizedFlowFormulations (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (capLower capUpper : ↥E → ℝ)
    (gain : ↥E → ℝ → WithBot ℝ) (demand : V → ℝ) (sink : V)
    (penalty : V → ℝ) where
  IsPseudoflow : (↥E → ℝ) → Prop
  pseudoflow_iff : ∀ f : ↥E → ℝ,
    IsPseudoflow f ↔ ∀ e : ↥E, capLower e ≤ f e ∧ f e ≤ capUpper e
  excess : (↥E → ℝ) → V → WithBot ℝ
  excess_eq : ∀ f : ↥E → ℝ, ∀ i : V,
    excess f i =
      (∑ e ∈ Finset.univ.filter (fun e : ↥E => e.val.2 = i), gain e (f e)) +
        ↑(-(∑ e ∈ Finset.univ.filter (fun e : ↥E => e.val.1 = i), f e) - demand i)
  IsSinkFeasible : (↥E → ℝ) → Prop
  sinkFeasible_iff : ∀ f : ↥E → ℝ,
    IsSinkFeasible f ↔
      IsPseudoflow f ∧ (∀ i : V, i ≠ sink → 0 ≤ excess f i) ∧ ⊥ < excess f sink
  IsSinkOptimal : (↥E → ℝ) → Prop
  sinkOptimal_iff : ∀ f : ↥E → ℝ,
    IsSinkOptimal f ↔
      IsSinkFeasible f ∧
        ∀ g : ↥E → ℝ, IsSinkFeasible g → excess g sink ≤ excess f sink
  symmetricCost : (V → ℝ) → ℝ
  symmetricCost_eq : ∀ lam : V → ℝ, symmetricCost lam = ∑ i, penalty i * lam i
  IsSymmetricFeasible : (↥E → ℝ) → (V → ℝ) → Prop
  symmetricFeasible_iff : ∀ f : ↥E → ℝ, ∀ lam : V → ℝ,
    IsSymmetricFeasible f lam ↔
      IsPseudoflow f ∧ (∀ i : V, 0 ≤ lam i) ∧ ∀ i : V, 0 ≤ excess f i + ↑(lam i)
  IsSymmetricOptimal : (↥E → ℝ) → (V → ℝ) → Prop
  symmetricOptimal_iff : ∀ f : ↥E → ℝ, ∀ lam : V → ℝ,
    IsSymmetricOptimal f lam ↔
      IsSymmetricFeasible f lam ∧
        ∀ g : ↥E → ℝ, ∀ mu : V → ℝ,
          IsSymmetricFeasible g mu → symmetricCost lam ≤ symmetricCost mu

/-- **The concave generalized flow problem.** Given a finite vertex type `V` with arc
set `E : Finset (V × V)` (no parallel arcs by construction; no opposite arcs and no
loops by `noOpposite`), capacities `capLower e ≤ capUpper e` (`cap_le`) and gain
functions `gain e : ℝ → WithBot ℝ` with values in `ℝ ∪ {-∞}`, continuous
(`gain_continuous`), increasing (`gain_monotone`) and concave (`gain_concave`) on
`[capLower e, capUpper e]`, demands `demand i`, a distinguished sink node `sink`, and
penalty factors `penalty i > 0` (`penalty_pos`), the bundled formulations are: a
pseudoflow `f` takes values within the capacities (`IsPseudoflow`, `pseudoflow_iff`);
its excess at `i` is
`excess f i = ∑_{j : ji ∈ E} Γ_{ji}(f_{ji}) - ∑_{j : ij ∈ E} f_{ij} - demand i`
(`excess_eq`), equal to `-∞` when some incoming gain is `-∞`. In the sink formulation,
a pseudoflow is feasible when `e_i ≥ 0` for `i ≠ sink` and `e_sink > -∞`
(`IsSinkFeasible`, `sinkFeasible_iff`), and optimal when it maximizes `e_sink` over
feasible pseudoflows (`IsSinkOptimal`, `sinkOptimal_iff`). In the symmetric
formulation, the cost is `∑ i, penalty i * lam i`
(`symmetricCost`, `symmetricCost_eq`), feasible when `f` is a pseudoflow, `lam ≥ 0`
and `e_i + lam i ≥ 0` (`IsSymmetricFeasible`, `symmetricFeasible_iff`), and optimal
when it minimizes the cost over feasible pairs
(`IsSymmetricOptimal`, `symmetricOptimal_iff`).

`V` is assumed nonempty since the sink formulation names a node; `increasing` is read
as monotone (nondecreasing); loops are excluded by `noOpposite`.

Source: L. A. Végh, "Concave generalized flows with applications to market
equilibria", _Mathematics of Operations Research_ 39(2):573–596, 2014, Section 2,
<https://doi.org/10.1287/moor.2013.0623>. -/
public def_wanted concaveGeneralizedFlowProblem (V : Type*) [Fintype V]
    [DecidableEq V] [Nonempty V] (E : Finset (V × V))
    (noOpposite : ∀ i j : V, (i, j) ∈ E → i ≠ j ∧ (j, i) ∉ E)
    (capLower capUpper : ↥E → ℝ)
    (cap_le : ∀ e : ↥E, capLower e ≤ capUpper e)
    (gain : ↥E → ℝ → WithBot ℝ)
    (gain_continuous :
      ∀ e : ↥E, ContinuousOn (gain e) (Set.Icc (capLower e) (capUpper e)))
    (gain_monotone :
      ∀ e : ↥E, MonotoneOn (gain e) (Set.Icc (capLower e) (capUpper e)))
    (gain_concave : ∀ e : ↥E, ∀ x ∈ Set.Icc (capLower e) (capUpper e),
      ∀ y ∈ Set.Icc (capLower e) (capUpper e), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → ∀ gx gy : ℝ, gain e x = ↑gx → gain e y = ↑gy →
      (↑(a * gx + b * gy) : WithBot ℝ) ≤ gain e (a * x + b * y))
    (demand : V → ℝ) (sink : V) (penalty : V → ℝ)
    (penalty_pos : ∀ i : V, 0 < penalty i) :
    ConcaveGeneralizedFlowFormulations V E capLower capUpper gain demand sink
      penalty

end WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted
