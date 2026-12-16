/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/71.lean` (google-deepmind/formal-conjectures, commit
ee045733ed45dd6c40352d322ca2268ea8abc3a5):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 71
-/
module

public import MathlibExt.Combinatorics.AP.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Rat.Cast.Order
public import Batteries.Util.ProofWanted

@[expose] public section

open SimpleGraph

namespace MathlibExt.GraphTheory.ErdosProblem71Wanted

/-! Source record `FC-ErdosProblem71`, ported from FormalConjectures
`ErdosProblems/71.lean` (`theorem erdos_71`) and checked against
erdosproblems.com/71. `IsAPOfLength` is MathlibExt's; average degree is
entry-local (used once). The `answer(True)` wrapper is elaborated to a direct
proposition. Status: resolved true (Erdős–Burr conjecture, proved by
Bollobás [Bo77]; optimal `c(P)` unknown). -/

/-- The average degree of `G`. -/
noncomputable def averageDegree {α : Type*} [Fintype α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : ℚ :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

/-- Every even-containing infinite AP forces cycles at high average degree. -/
def conjecture : Prop :=
  ∀ P : Set ℕ, P.IsAPOfLength ⊤ → (∃ n ∈ P, Even n) →
    ∃ c : ℚ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], c ≤ averageDegree G →
        ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length ∈ P

/--
Resolved true: The site and database record 'proved (Lean)' (Bollobas 1977). Bollobas's Theorem
1' gives a vertex x0 with d = k+1 paths of length s into a path P whenever the minimum degree is
>= ((k+1)^s - 1)/k. Pigeonhole on endpoints gives a cycle of length 2s + (multiple of k) for any
modulus k, including even k. Pick k = d (the AP difference) and 2s >= a with 2s ≡ a (mod d):
possible because P contains an even number. That cycle length lies in P, with the length >=
first term handled. High average degree gives a subgraph of high minimum degree. MathlibExt
Set.IsAPOfLength ⊤ forces an infinite AP (difference >= 1). This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: T. F. Bloom, Erdos
Problem #71 (accessed 26 Nov 2026), https://www.erdosproblems.com/71; B. Bollobas, Cycles modulo
k, Bull. London Math. Soc. 9 (1977) 97-98,
https://jayyhk.github.io/papers/bollobas1977/bollobas1977.pdf; formal proof linked from
formal-conjectures erdos_71,
https://github.com/Jayyhk/erdos-lean/blob/110d489ed5c07e5b216453e092e9113127c98c9a/problems/71/Erdos71.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem71`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GraphTheory.ErdosProblem71Wanted
