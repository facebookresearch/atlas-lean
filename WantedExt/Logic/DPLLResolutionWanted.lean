/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth

@[expose] public section

namespace MathlibExt.Logic.DPLLResolutionWanted

open Cslib.Logic.LegacyPL

/-- Restrict `F` by an assignment history, listed with the most recent assignment first. -/
def residual (F : CNF) (assignment : List (Nat × Bool)) : CNF :=
  assignment.foldr (fun literal formula => formula.restrict literal) F

/-- A finite failing DPLL tree carrying assignment histories. Starting at `[]`, freshness
ensures that each history represents a partial assignment to the variables of `F`.
Decision nodes have both Boolean extensions; unit nodes have the satisfying extension of a
residual unit clause; leaves falsify an original clause. A unit clause has one distinct literal,
allowing repeated copies of that literal in the list representation.

Source: J. Nordström, *On the interplay between proof complexity and SAT solving*,
ACM SIGLOG News 2(3):19–44 (2015), Section 3. -/
inductive FailingDPLLTree (F : CNF) : List (Nat × Bool) → Type
  /-- A conflict with an original clause. -/
  | conflict {assignment : List (Nat × Bool)} {C : CNFClause}
      (hC : C ∈ F) (hfalse : ∀ literal ∈ C, (literal.1, !literal.2) ∈ assignment) :
      FailingDPLLTree F assignment
  /-- Branch on a previously unassigned variable of the formula. -/
  | decision {assignment : List (Nat × Bool)} (x : Nat)
      (hvar : x ∈ F.vars) (hfresh : x ∉ assignment.map Prod.fst)
      (yes : FailingDPLLTree F ((x, true) :: assignment))
      (no : FailingDPLLTree F ((x, false) :: assignment)) :
      FailingDPLLTree F assignment
  /-- Assign the literal satisfying a residual unit clause. -/
  | unit {assignment : List (Nat × Bool)} (literal : Nat × Bool)
      (hfresh : literal.1 ∉ assignment.map Prod.fst)
      (hunit : ∃ C ∈ residual F assignment, C.toFinset = {literal})
      (child : FailingDPLLTree F (literal :: assignment)) :
      FailingDPLLTree F assignment

/-- The number of conflict leaves, counting a unit node's sole subtree once. -/
def FailingDPLLTree.leafCount {F : CNF} {assignment : List (Nat × Bool)} :
    FailingDPLLTree F assignment → Nat
  | .conflict _ _ => 1
  | .decision _ _ _ yes no => yes.leafCount + no.leafCount
  | .unit _ _ _ child => child.leafCount

/-- An unsatisfiable CNF formula with `n` variables and a failing DPLL tree with `s` leaves
has a tree-like resolution refutation with weakening containing at most `2 * s * (n + 1) - 1`
nodes. This explicit bound gives the `O(s * n)` bound for `n ≥ 1` and also covers `n = 0`.

Sources: J. Nordström, *On the interplay between proof complexity and SAT solving*,
ACM SIGLOG News 2(3):19–44 (2015), Section 3,
https://jakobnordstrom.se/docs/publications/InterplayProofCplxSAT.pdf;
P. Beame, H. Kautz and A. Sabharwal, *Towards understanding and harnessing the potential of
clause learning*, JAIR 22:319–351 (2004), Section 1, https://arxiv.org/abs/1107.0044.
The explicit bound follows by expanding each unit node into a decision with an immediate
conflict on the opposite branch, then labelling the expanded tree from its leaves to its root. -/
public theorem_wanted failing_dpll_tree_resolution_refutation_holds
    (F : CNF) (n s : Nat) (hunsat : ¬ CNFSat F) (hn : F.vars.card = n)
    (tree : FailingDPLLTree F []) (hs : tree.leafCount = s) :
    ∃ refutation : CNF.ResolutionTree F [], refutation.proofSize ≤ 2 * s * (n + 1) - 1

end MathlibExt.Logic.DPLLResolutionWanted
