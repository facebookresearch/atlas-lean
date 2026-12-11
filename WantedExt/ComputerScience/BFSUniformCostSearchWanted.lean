/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Planning.BestFirstSearch
public import CSLibExt.Planning.IterativeDeepening
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Completeness and optimality of breadth-first and uniform-cost search -/

namespace Cslib.Planning.DeterministicSearch

open Set
open scoped NNReal

/-- In a finitely branching deterministic problem with a reachable goal, breadth-first tree
search returns a shortest solution. The constant score makes the insertion order a FIFO queue.
If `d` is the minimum solution length, the number of removals, including the selected goal, is at
most the number of legal plans from the initial state of length at most `d`, including the empty
plan. Different plans to the same state count as different tree nodes. Any fuel at least the
required number of removals returns the same solution.

If instead the priority is the accumulated cost and every step costs at least one common
`ε > 0`, uniform-cost search returns a minimum-cost solution at
some finite fuel and at every larger fuel. The guarantee applies in tree mode and in graph
mode, with or without reopening. In both searches a goal is tested on selection, not insertion,
and the result permits any fixed finite enumeration of the actions at each state. Finite
branching guarantees that such enumerations exist; the state type need not be finite or have a
given equality algorithm.

Sources: R. E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
Artificial Intelligence 27 (1985), §2, pp. 98–99, https://doi.org/10.1016/0004-3702(85)90084-0,
for shortest breadth-first solutions. The source does not prove the exact removal bound in the
fuel-bounded interface used here. P. E. Hart, N. J. Nilsson and B. Raphael, *A formal basis for
the heuristic determination of minimum cost paths*, IEEE Transactions on Systems Science and
Cybernetics 4 (1968), Theorem 1, https://doi.org/10.1109/TSSC.1968.300136, for the minimum-cost
result with the zero heuristic and a positive common arc-cost bound. The source does not prove
that result for this Lean interface, including its tree and no-reopening variants. -/
public theorem_wanted breadthFirst_and_uniformCost_complete_optimal {State : Type*}
    (P : Problem State) (hbranch : P.FinitelyBranching) (hgoal : Nonempty (P.Solution P.initial)) :
    let bfs (actions : ∀ s, FinEnum (P.Action s)) (fuel : ℕ) :=
      @bestFirst State ℕ P (Classical.decEq State) actions inferInstance (fun _ _ _ ↦ 0) .tree fuel
    let ucs (actions : ∀ s, FinEnum (P.Action s)) (mode : BestFirst.Mode) (fuel : ℕ) :=
      @bestFirst State ℝ≥0 P (Classical.decEq State) actions inferInstance (fun _ _ g ↦ g) mode fuel
    (∃ d : ℕ, IsLeast {n | ∃ sol : P.Solution P.initial, sol.val.length = n} d ∧
      Finite {p : P.Plan P.initial // p.length ≤ d} ∧
      ∀ actions : ∀ s, FinEnum (P.Action s),
        ∃ sol : P.Solution P.initial, sol.val.length = d ∧
          ∃ removals : ℕ, 0 < removals ∧
            removals ≤ Nat.card {p : P.Plan P.initial // p.length ≤ d} ∧
            ∀ fuel ≥ removals, bfs actions fuel = .success sol.val sol.val.cost) ∧
    (∀ ε : ℝ≥0, 0 < ε → (∀ (s : State) (a : P.Action s), ε ≤ P.stepCost s a) →
      ∀ (actions : ∀ s, FinEnum (P.Action s)) (mode : BestFirst.Mode),
        ∃ sol : P.Solution P.initial,
          (∀ other : P.Solution P.initial, sol.val.cost ≤ other.val.cost) ∧
          ∃ removals : ℕ, 0 < removals ∧
            ∀ fuel ≥ removals, ucs actions mode fuel = .success sol.val sol.val.cost)

end Cslib.Planning.DeterministicSearch
