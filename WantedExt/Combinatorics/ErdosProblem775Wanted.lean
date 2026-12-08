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
**The registered form of Erdős Problem 775, as a statement.** The conjunction of two statements on
$3$-uniform hypergraphs and two bounds for graphs, where a clique is a maximal complete subgraph and
the clique sizes of a hypergraph or graph are the distinct sizes of its cliques: first, there is no
natural number $C$ such that for infinitely many $n$ some $3$-uniform hypergraph on $n$ vertices has
at least $n - C$ clique sizes; second, there is a function $f$ from the natural numbers to
themselves with $f(n) \to \infty$ such that, for all sufficiently large $n$, every $3$-uniform
hypergraph on $n$ vertices has at most $n - f(n)$ clique sizes; third, there is a real number $C$
such that for every $n$ some simple graph on $n$ vertices has at least $n - \log_2 n - C$ clique
sizes; fourth, there is a real number $C$ such that for every $n$ every simple graph on $n$ vertices
has at most $n - \log_2 n + C$ clique sizes.

Whether there is a $3$-uniform hypergraph on $n$ vertices that contains cliques (maximal complete
subgraphs) of at least $n - O(1)$ different sizes is posed in Erdős Problems, Problem 775
(erdosproblems.com/775), which reports (as of 28 November 2026) “The answer is no, as proved by Gao”
(J. Gao, On cliques in hypergraphs, J. Combin. Theory Ser. B 180 (2026), 84–93; arXiv:2510.14804).

As of 7 December 2026, the first hypergraph part is settled by Theorem 1.1 of J. Gao, “On cliques in
hypergraphs”, J. Combin. Theory Ser. B 180 (2026), 84–93 (text and numbering of arXiv:2510.14804v3):
“For any integers $k\geq 3$ and $C\geq 0$, there exists a constant $N=N(k,C)$ such that for all
$n\geq N$, every $n$-vertex $k$-uniform hypergraph contains no more than $n-C$ different sizes of
cliques.” The second is settled by the paper's abstract: “We prove that for any $k \ge 3$, every
$k$-uniform hypergraph on $n$ vertices contains at most $n - \omega(1)$ different sizes of cliques
(maximal complete subgraphs). In particular, the 3-uniform case answers a question of Erdős.” The
two bounds for graphs are stated in Gao (2026, §1) as results of Spencer (1971) and Moon–Moser
(1965); those papers were not read here, so this line does not record those parts as settled.
Section 1 of Gao's paper, where $\log$ is to the base $2$ and $g(n,k)$ is “the largest possible
number of distinct clique sizes in a $k$-uniform hypergraph of $n$ vertices”, attributes them to J.
W. Moon and L. Moser (1965), who proved “$n-\log n-2\log\log n<g(n,2)\leq n-\lfloor\log n\rfloor$”,
and to J. H. Spencer (1971), who proved “that $g(n,2)>n-\log n-O(1)$”.

Source: J. Gao, On cliques in hypergraphs, J. Combin. Theory Ser. B 180 (2026), 84–93,
https://doi.org/10.1016/j.jctb.2026.07.001 (arXiv:2510.14804v3); J. W. Moon and L. Moser, On cliques
in graphs, Israel J. Math. 3(1) (1965), 23–28, https://doi.org/10.1007/BF02760024; J. H. Spencer, On
cliques in graphs, Israel J. Math. 9(4) (1971), 419–421, https://doi.org/10.1007/BF02771457; J.
Yang, L. Yu and L. Zhang, On the distinct maximal-clique sizes in k-uniform hypergraphs,
arXiv:2607.27837v2 (2026, unrefereed), https://arxiv.org/abs/2607.27837; Erdős Problems #775,
https://www.erdosproblems.com/775.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.ErdosProblem775Wanted
