/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Bounds.Basic

/-! # Greedy guarantees for budgeted measurement selection

The budgeted measurement-selection problem of Ye, Paré and Sundaram recasts as the maximization
of a set function over a finite ground set under a knapsack constraint, solved by a greedy
algorithm that evaluates the objective only approximately. This module states the two
performance guarantees: the one for the log-determinant (D-optimal) objective, which is
submodular, and the one for the trace (A-optimal) objective, which is not, where the guarantee
degrades through the greedy submodularity ratios.

## Main definitions

* `KnapsackSelection`: the data of the recast problem, with the approximately evaluated
  objective.
* `IsGreedyRun`: a run of the source's greedy algorithm, with the chain of partial selections
  it builds.
* `IsType1Ratio`, `IsType2Ratio`: the two greedy submodularity ratios of a run.

## Main statements

* `greedy_logDet_bound`: the guarantee for a submodular objective.
* `greedy_trace_bound`: the guarantee through the submodularity ratios.

## References

* L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks Using
  Limited Measurements*, SIAM Journal on Control and Optimization **60** (2022), S49–S74,
  [doi:10.1137/20m1377801](https://doi.org/10.1137/20m1377801); read in arXiv:2105.04750v1,
  whose numbering is used: Section 5.2.3 (Problem (P)), Algorithm 2, Definition 5.5,
  Theorem 5.4 and Theorem 5.7.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MeasurementSelectionGreedyWanted

open Finset

/-- The data of the source's Problem (P): a finite ground set of candidate measurements, a
positive cost for each, a budget, the objective to maximize, and the approximation of the
objective that the algorithm actually evaluates, within `error / 2` of it everywhere. -/
structure KnapsackSelection (M : Type*) [Fintype M] [DecidableEq M] where
  /-- The cost of each candidate measurement. -/
  cost : M → ℝ
  /-- Every candidate costs something. -/
  cost_pos : ∀ y, 0 < cost y
  /-- The budget. -/
  budget : ℝ
  /-- The objective to maximize, zero on the empty selection. -/
  objective : Finset M → ℝ
  /-- The objective vanishes on the empty selection. -/
  objective_empty : objective ∅ = 0
  /-- The evaluated approximation of the objective. -/
  approx : Finset M → ℝ
  /-- The evaluation error. -/
  error : ℝ
  /-- The evaluation error is nonnegative. -/
  error_nonneg : 0 ≤ error
  /-- The evaluation is within half the error of the objective, on every selection. -/
  approx_close : ∀ Y, |approx Y - objective Y| ≤ error / 2

namespace KnapsackSelection

variable {M : Type*} [Fintype M] [DecidableEq M] (P : KnapsackSelection M)

/-- The cost of a selection is the sum of its measurements' costs. -/
def setCost (Y : Finset M) : ℝ := ∑ y ∈ Y, P.cost y

/-- A selection is feasible when it stays within the budget. -/
def Feasible (Y : Finset M) : Prop := P.setCost Y ≤ P.budget

/-- An optimal selection is a feasible one of greatest objective value. -/
def IsOptimal (Y : Finset M) : Prop :=
  P.Feasible Y ∧ ∀ Z, P.Feasible Z → P.objective Z ≤ P.objective Y

/-- The loop of the source's Algorithm 2, written on the order in which it removes candidates.
`GreedySteps order acc chain` says that, with the candidates of `order` still to consider and
`acc` the selection built so far, the loop takes the candidates in that order — each of maximal
objective gain per unit cost among those still to consider, as evaluated by `approx` — adding
one to the selection exactly when it fits in the budget, and that `chain` lists the selections
held before each step and after the last. -/
def GreedySteps : List M → Finset M → List (Finset M) → Prop
  | [], acc, chain => chain = [acc]
  | y :: ys, acc, chain =>
      (∀ z ∈ y :: ys,
          (P.approx (insert z acc) - P.approx acc) / P.cost z ≤
            (P.approx (insert y acc) - P.approx acc) / P.cost y) ∧
      ∃ rest, chain = acc :: rest ∧
        GreedySteps ys
          (if P.setCost (insert y acc) ≤ P.budget then insert y acc else acc) rest

/-- A run of the source's Algorithm 2: it takes the best single candidate `best` by the
evaluated objective, runs the loop over every candidate once from the empty selection, building
the chain `chain` of partial selections, and returns whichever of the two has the greater
evaluated value. -/
def IsGreedyRun (chain : List (Finset M)) (output : Finset M) : Prop :=
  ∃ (order : List M) (best : M) (final : Finset M),
    order.Nodup ∧ (∀ y, y ∈ order) ∧
    (∀ z, P.approx {z} ≤ P.approx {best}) ∧
    P.GreedySteps order ∅ chain ∧ chain.getLast? = some final ∧
    output = if P.approx final ≤ P.approx {best} then {best} else final

/-- The source's Definition 5.5, type 1: the greatest `γ` for which, at every selection of the
run's chain, the gains of the single measurements of a set `A` sum to at least `γ` times the
gain of `A` taken at once. -/
def IsType1Ratio (chain : List (Finset M)) (γ : ℝ) : Prop :=
  IsGreatest
    {g : ℝ | ∀ A : Finset M, ∀ Y ∈ chain,
      g * (P.objective (A ∪ Y) - P.objective Y) ≤
        ∑ y ∈ A \ Y, (P.objective (insert y Y) - P.objective Y)} γ

/-- The source's Definition 5.5, type 2: the greatest `γ` for which the best single
measurement's value is at least `γ` times the gain of any measurement that the budget stops the
run from adding at a selection of its chain. -/
def IsType2Ratio (chain : List (Finset M)) (best : M) (γ : ℝ) : Prop :=
  IsGreatest
    {g : ℝ | ∀ Y ∈ chain, ∀ y, y ∉ Y → P.budget < P.cost y + P.setCost Y →
      g * (P.objective (insert y Y) - P.objective Y) ≤ P.objective {best} - P.objective ∅} γ

/-- The least cost of a candidate measurement. -/
def minCost [Nonempty M] : ℝ := univ.inf' univ_nonempty P.cost

/-- The greatest cost of a candidate measurement. -/
def maxCost [Nonempty M] : ℝ := univ.sup' univ_nonempty P.cost

end KnapsackSelection

variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

/-- **Greedy guarantee for the log-determinant criterion** (Ye, Paré and Sundaram, Theorem 5.4).
Let `P` be a budgeted measurement-selection problem recast as the source's Problem (P), with an
objective that is monotone nondecreasing and submodular, as the log-determinant criterion
$f_{Pd}(\mathcal Y) = \ln\det(F_p + H(\mathcal Y)) - \ln\det F_p$ is. Then the output
$\mathcal Y^g$ of any run of the source's Algorithm 2 on `P` satisfies

$$f_{Pd}(\mathcal Y^g) \ \ge\ \tfrac12 (1 - e^{-1}) f_{Pd}(\mathcal Y^\star)
  - \Bigl(\frac{B}{c_{\min}} + \frac32\Bigr)\varepsilon,$$

where $\mathcal Y^\star$ is an optimal selection, $B$ the budget, $c_{\min}$ the least cost of a
candidate measurement, and $\varepsilon$ the evaluation error of the approximation the run uses.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, SIAM Journal on Control and Optimization 60 (2022), S49–S74,
doi:10.1137/20m1377801; arXiv:2105.04750v1, Theorem 5.4, stated there for the log-determinant
objective of its (42), whose monotonicity and submodularity are hypotheses here. -/
public theorem_wanted greedy_logDet_bound
    (P : KnapsackSelection M) (chain : List (Finset M)) (output optimal : Finset M)
    (hmono : ∀ Y Z : Finset M, Y ⊆ Z → P.objective Y ≤ P.objective Z)
    (hsub : ∀ (Y Z : Finset M) (y : M), Y ⊆ Z →
      P.objective Z + P.objective (insert y Y) ≤ P.objective (insert y Z) + P.objective Y)
    (hrun : P.IsGreedyRun chain output) (hopt : P.IsOptimal optimal) :
    (1 - Real.exp (-1)) / 2 * P.objective optimal -
        (P.budget / P.minCost + 3 / 2) * P.error ≤ P.objective output

/-- **Greedy guarantee for the trace criterion** (Ye, Paré and Sundaram, Theorem 5.7). For the
trace criterion $f_{Pa}(\mathcal Y) = \operatorname{tr}(F_p^{-1})
- \operatorname{tr}((F_p + H(\mathcal Y))^{-1})$, which is monotone nondecreasing but in general
not submodular, the guarantee degrades through the two greedy submodularity ratios
$\gamma_1, \gamma_2 \ge 0$ of the run (Definition 5.5): the output $\mathcal Y^g$ of any run of
the source's Algorithm 2 satisfies

$$f_{Pa}(\mathcal Y^g) \ \ge\ \frac{\min\{\gamma_2, 1\}}{2}(1 - e^{-\gamma_1})
  f_{Pa}(\mathcal Y^\star) - \Bigl(\frac{B + c_{\max}}{c_{\min}} + 1\Bigr)\varepsilon,$$

where $\mathcal Y^\star$ is an optimal selection, $B$ the budget, $c_{\min}$ and $c_{\max}$ the
least and greatest costs of a candidate measurement, and $\varepsilon$ the evaluation error of
the approximation the run uses.

Source: L. Ye, P. E. Paré and S. Sundaram, *Parameter Estimation in Epidemic Spread Networks
Using Limited Measurements*, SIAM Journal on Control and Optimization 60 (2022), S49–S74,
doi:10.1137/20m1377801; arXiv:2105.04750v1, Theorem 5.7, stated there for the trace objective
of its (39), whose monotonicity is a hypothesis here. -/
public theorem_wanted greedy_trace_bound
    (P : KnapsackSelection M) (chain : List (Finset M)) (output optimal : Finset M)
    (best : M) (γ₁ γ₂ : ℝ)
    (hmono : ∀ Y Z : Finset M, Y ⊆ Z → P.objective Y ≤ P.objective Z)
    (hγ₁ : P.IsType1Ratio chain γ₁) (hγ₁0 : 0 ≤ γ₁)
    (hγ₂ : P.IsType2Ratio chain best γ₂) (hγ₂0 : 0 ≤ γ₂)
    (hrun : P.IsGreedyRun chain output) (hopt : P.IsOptimal optimal) :
    min γ₂ 1 / 2 * (1 - Real.exp (-γ₁)) * P.objective optimal -
        ((P.budget + P.maxCost) / P.minCost + 1) * P.error ≤ P.objective output

end WantedExt.Biology.Epidemiology.MeasurementSelectionGreedyWanted
