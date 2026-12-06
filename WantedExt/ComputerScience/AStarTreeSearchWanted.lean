/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Planning.BestFirstSearch
public import Mathlib.Logic.Relation

set_option autoImplicit false

open scoped ENNReal NNReal

namespace Cslib.Planning.DeterministicSearch

/-- **A* tree search is optimal under an admissible heuristic.** For a finitely branching
problem with step costs uniformly bounded below by a positive `ε` and an attained optimum
`optimal`, a nonnegative admissible heuristic gives a successful finite-fuel tree search
returning a goal plan whose actual and recorded costs equal `optimal.val.cost`. Every non-goal
node selected for expansion in the execution from the initial frontier has `g + h ≤ C*`,
where `C* = optimal.val.cost`. Only finitely many legal action histories from the initial state
have cost at most `C*`, including histories with repeated states, and the heuristic is zero
at every goal. The `FinEnum` instances supply the finite branching and action order required
by `bestFirst`; reachability below uses exactly its successful `Frontier.advance` steps.

Source: P. E. Hart, N. J. Nilsson and B. Raphael, *A Formal Basis for the Heuristic Determination
of Minimum Cost Paths*, IEEE Transactions on Systems Science and Cybernetics 4(2) (1968),
100–107, Lemma 1, its corollary and Theorem 1, pp. 102–103. Tree search applies A* to the
search tree, retaining distinct action histories without duplicate detection.
https://ai.stanford.edu/~nilsson/OnlinePubs-Nils/PublishedPapers/astar.pdf -/
public theorem_wanted astar_tree_optimal {State : Type*} (P : Problem State)
    [DecidableEq State] [∀ s, FinEnum (P.Action s)]
    (ε : ℝ≥0) (hε : 0 < ε) (hstep : ∀ s (a : P.Action s), ε ≤ P.stepCost s a)
    (optimal : P.Solution P.initial)
    (hoptimal : P.optimalCost P.initial = (optimal.val.cost : ℝ≥0∞))
    (h : State → ℝ≥0) (hadmissible : ∀ s, (h s : ℝ≥0∞) ≤ P.optimalCost s) :
    (∃ (fuel : ℕ) (plan : P.Plan P.initial),
      bestFirst P (fun s _ g => g + h s) .tree fuel =
        .success plan optimal.val.cost ∧
      P.goal plan.endState ∧ plan.cost = optimal.val.cost) ∧
    (∀ (frontier : BestFirst.Frontier P) (i : ℕ) (node : BestFirst.Node P),
      Relation.ReflTransGen
        (fun before after =>
          BestFirst.Frontier.advance P (fun s _ g => g + h s) .tree before = .ok after)
        (BestFirst.Frontier.initial P .tree) frontier →
      BestFirst.Frontier.select P (fun s _ g => g + h s) frontier.openNodes = some i →
      (frontier.openNodes.drop i).head? = some node →
      ¬ P.goal node.state → node.cost + h node.state ≤ optimal.val.cost) ∧
    Set.Finite {plan : P.Plan P.initial | plan.cost ≤ optimal.val.cost} ∧
    (∀ s, P.goal s → h s = 0)

end Cslib.Planning.DeterministicSearch
