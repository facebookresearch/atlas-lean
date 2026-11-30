/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Basic
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.BottomUp
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.Memoized
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Framework.RodCutting

@[expose] public section

/-!
# Dynamic programming framework

Generic dynamic programming over a well-founded dependency relation with
explicit dependency lists: the unique solution (`Problem.existsUnique_solution`,
Basic), bottom-up evaluation along a dependency schedule with exact `TimeM` cost
charged per occurrence (BottomUp), memoized top-down evaluation with exact cost from
the empty cache over the reachable subproblems of a finite subproblem type
(Memoized), and rod cutting as the worked instance, which reproduces the library's
revenue table when addition preserves the order and matches its cost
(Framework/RodCutting).

Sources: CLRS, fourth edition, chapter 14, for the method.
-/
