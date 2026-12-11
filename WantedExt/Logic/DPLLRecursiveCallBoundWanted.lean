/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logic.DPLLFuelSuffices

@[expose] public section

namespace Cslib.Algorithms.SAT.DPLL.RecursiveCallBoundWanted

open Cslib.Logic.LegacyPL

def recursiveCallsWithFuel : Nat → CNF → Nat
  | 0, _ => 1
  | fuel + 1, formula =>
      if formula.isEmpty then
        1
      else if formula.any List.isEmpty then
        1
      else
        match firstUnit formula with
        | some literal => 1 + recursiveCallsWithFuel fuel (CNF.restrict literal formula)
        | none =>
            match firstVariable formula with
            | none => 1
            | some x =>
                let trueFormula := CNF.restrict (x, true) formula
                1 + recursiveCallsWithFuel fuel trueFormula +
                  (if decideWithFuel fuel trueFormula then 0
                   else recursiveCallsWithFuel fuel (CNF.restrict (x, false) formula))

/-- **Recursive-call bound for deterministic DPLL.** For every finite CNF formula `F`,
with `n = F.vars.card` distinct occurring variables, `dpll F` makes at most `2^(n+1) - 1`
calls to `decideWithFuel`. The formula is an ordered list of ordered clauses with literals
in `Nat × Bool`, including variable zero. `recursiveCallsWithFuel` counts the root and
each visited child once, including terminal calls: a unit step contributes one child;
a split visits the true child first and the false child only if the true child fails.
Tests, clause scans, and restriction computation are not charged.

Source: University of Freiburg, [SAT, Lecture 3](https://cca.informatik.uni-freiburg.de/sat/ss23/03/),
the DPLL binary search tree of depth at most the number of variables; the node count uses the
unit and split clauses of
[`decideWithFuel`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Algorithms/SAT/DPLL/Solver.lean#L89-L104). -/
public theorem_wanted recursive_call_bound (F : CNF) :
  recursiveCallsWithFuel F.vars.card F ≤ 2 ^ (F.vars.card + 1) - 1

end Cslib.Algorithms.SAT.DPLL.RecursiveCallBoundWanted
