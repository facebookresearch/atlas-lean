/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/775.lean` (google-deepmind/formal-conjectures, commit
a068a0b37e7092784c4d06f8f9ac42bc6b130e8b):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 775
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter

namespace MathlibExt.Combinatorics.ErdosProblem775Wanted

/-! Source record `FC-ErdosProblem775`, ported from FormalConjectures
`ErdosProblems/775.lean` and checked against erdosproblems.com/775.
`ThreeUniformHypergraph` and its clique-size API are inlined from FC's
`FormalConjecturesForMathlib`; graph clique sizes reuse
`SimpleGraph.maximalCliqueSizes`. The upstream negative answer is elaborated
to a negation. Gao refuted the historical question; the registered conjunction
of that refutation and the three established bounds is claimed to hold. -/

/-- A 3-uniform hypergraph: a set of 3-element finsets of vertices. -/
structure ThreeUniformHypergraph (V : Type) where
  /-- The edges, as sets of vertices (of size 3, by `uniform`). -/
  edges : Set (Finset V)
  uniform : ∀ e ∈ edges, e.card = 3

namespace ThreeUniformHypergraph

/-- `S` spans a complete subgraph of `H`. -/
def IsCompleteSubgraph {V : Type} (H : ThreeUniformHypergraph V)
    (S : Finset V) : Prop :=
  ∀ e : Finset V, e ⊆ S → e.card = 3 → e ∈ H.edges

/-- The set of sizes of the cliques (maximal complete subgraphs) of `H`. -/
def cliqueSizes {V : Type} (H : ThreeUniformHypergraph V) : Set ℕ :=
  { k | ∃ S : Finset V, Maximal (IsCompleteSubgraph H) S ∧ S.card = k }

end ThreeUniformHypergraph

/-- Clique-size counts in hypergraphs and graphs. -/
def conjecture : Prop :=
  (¬ ∃ C : ℕ, ∃ᶠ n : ℕ in atTop, ∃ H : ThreeUniformHypergraph (Fin n),
    n - C ≤ (ThreeUniformHypergraph.cliqueSizes H).ncard) ∧
  (∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : ThreeUniformHypergraph (Fin n),
      (ThreeUniformHypergraph.cliqueSizes H).ncard + f n ≤ n) ∧
  (∃ C : ℝ, ∀ n : ℕ, ∃ G : SimpleGraph (Fin n),
    (n : ℝ) - Real.logb 2 (n : ℝ) - C ≤ ((G.maximalCliqueSizes).ncard : ℝ)) ∧
  (∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    ((G.maximalCliqueSizes).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C)

/--
Whether there is a $3$-uniform hypergraph on $n$ vertices that contains cliques (maximal complete
subgraphs) of at least $n - O(1)$ different sizes is posed in Erdős Problems, Problem 775
(erdosproblems.com/775), which reports (as of 28 November 2026) “The answer is no, as proved by Gao”
(J. Gao, On cliques in hypergraphs, J. Combin. Theory Ser. B 180 (2026), 84–93; arXiv:2510.14804).

The registered conjunction states the negative answer to the historical question together with three
bounds. Source: J. Gao, On cliques in hypergraphs, J. Combin. Theory Ser. B 180 (2026), 84–93,
https://doi.org/10.1016/j.jctb.2026.07.001 (arXiv:2510.14804v3); J. Yang, L. Yu and L. Zhang, On the
distinct maximal-clique sizes in k-uniform hypergraphs, arXiv:2607.27837v2 (2026, unrefereed),
https://arxiv.org/abs/2607.27837; Erdos Problems #775, https://www.erdosproblems.com/775.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem775Wanted
