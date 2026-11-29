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
Basic), bottom-up evaluation in a topological order with exact `TimeM` cost
(BottomUp), memoized top-down evaluation with exact cost over the reachable
subproblems (Memoized), and rod cutting as the worked instance reproducing
the library's revenue table at the same cost (Framework/RodCutting).

Sources: CLRS, fourth edition, chapter 14, for the method.
-/
