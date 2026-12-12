/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import CSLibExt.Algorithms.Lean.Random.KargerMinCut
public import Mathlib.Basic.NNReal.Defs
public import CSLibExt.ComputerScience.CutsRespectingSpanningTree

/-! # Cuts that respect a spanning tree -/

@[expose] public section

namespace MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted

open Cslib.Algorithms.Lean.Karger
open scoped NNReal

/-- A nontrivial cut `X` k-respects `T` when `k ≥ 1` and at most `k` tree edges cross it. -/
def KRespects {V : Type*} [Fintype V] (st : State V) {G : SimpleGraph V}
    (T : G.Subgraph) (k : ℤ) (X : V → Bool) : Prop :=
  IsCut st X ∧ 1 ≤ k ∧ ((boundary T.spanningCoe X).card : ℤ) ≤ k

/-- The weight of the cut in the original graph, counting each undirected edge once. -/
noncomputable def cutWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ≥0) (X : V → Bool) : ℝ≥0 :=
  ∑ e ∈ boundary G X, w e

/-- The minimum 2-respecting cut problem asks for the least original-graph cut weight
among the cuts that 2-respect `T`. This predicate also requires that the value is attained. -/
def IsMinimumTwoRespectingCutWeight {V : Type*} [Fintype V] (st : State V)
    (G : SimpleGraph V) (T : G.Subgraph) (w : Sym2 V → ℝ≥0) (m : ℝ≥0) : Prop :=
  IsLeast {a | ∃ X : V → Bool, KRespects st T 2 X ∧ cutWeight G w X = a} m

end MathlibExt.ComputerScience.CutsRespectingSpanningTreeWanted
