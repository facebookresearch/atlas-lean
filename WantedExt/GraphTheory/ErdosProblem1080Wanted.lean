/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1080.lean` (google-deepmind/formal-conjectures, commit
2dafb2979e91c272a3152c91e02491f2674f946f):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1080
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem1080Wanted

/-! Source record `FC-ErdosProblem1080`, ported from FormalConjectures
`ErdosProblems/1080.lean` (`def IsBipartition`, `theorem erdos_1080`) and
checked against erdosproblems.com/1080. The historical positive proposition
is preserved as `mainPositive` (disproved); its negation is the unregistered
companion `disprovedMain`. Status: resolved false (De Caen–Székely;
formalized in Lean). -/

/-- `IsBipartition G X Y` means `X` and `Y` bipartition the vertices of `G`. -/
def IsBipartition {V : Type*} (G : SimpleGraph V) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ X ∪ Y = Set.univ ∧ ∀ ⦃u v⦄, G.Adj u v → (u ∈ X ↔ v ∈ Y)

/-- The historical claim: bipartite graphs with `⌊n ^ (2/3)⌋` vertices on one
side and linearly many edges contain a `C₆` (disproved). -/
def mainPositive : Prop :=
  ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (X Y : Set V),
    IsBipartition G X Y → X.ncard = ⌊(Fintype.card V : ℝ) ^ (2 / 3 : ℝ)⌋₊ →
    G.edgeSet.ncard ≥ c * Fintype.card V →
      ∃ (v : V) (walk : G.Walk v v), walk.IsCycle ∧ walk.length = 6

/-- Its disproof (companion). -/
def disprovedMain : Prop := ¬ mainPositive

/--
Resolved false: Local mainPositive is byte-for-byte the erdos_1080 Prop in the pinned plby file,
whose not_erdos_1080 proves its negation (0 sorry; axioms propext/choice/Quot.sound per its
#print). erdosproblems.com/1080: 'The answer is no, as shown by De Caen and Szekely', with f(n,
n^{2/3}) >> n^{58/57+o(1)} for C4/C6-free bipartite graphs (LUW94: n^{16/15+o(1)}). Polarity
refuted. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: Erdos Problems #1080 (status disproved (Lean)),
https://www.erdosproblems.com/1080; plby/lean-proofs Erdos1080.lean at 8822f7d,
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/v4.24.0/ErdosProblems/Erdos1080.lean;
D. de Caen and L. A. Szekely, The maximum size of 4- and 6-cycle free bipartite graphs on m,n
vertices (1992) 135-142, MR1218188, https://www.erdosproblems.com/bibs/DeSz92. Moved from
`OpenConjectures/GraphTheory/ErdosProblem1080`.
-/
public theorem_wanted mainPositive_refuted : ¬ mainPositive

end MathlibExt.GraphTheory.ErdosProblem1080Wanted
