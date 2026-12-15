/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1037.lean` (google-deepmind/formal-conjectures, commit
d84b4526a3216805f21a76456e93d47badb13a00):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1037
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter

namespace MathlibExt.GraphTheory.ErdosProblem1037Wanted

/-! Source record `FC-ErdosProblem1037`, ported from FormalConjectures
`ErdosProblems/1037.lean` (`def IsTrivialSet`, `theorem erdos_1037`,
`cambie_chan_hunter`) and checked against erdosproblems.com/1037. A
question of Chen and Erdős. Status: claimed not to hold (unrefereed)
(Cambie–Chan–Hunter; formalized in Lean). The historical positive claim
is preserved as `conjecture` (disproved); its negation is the
unregistered companion `disprovedForm`, and the Cambie–Chan–Hunter
construction is the unregistered established companion
`cambieChanHunter`. -/

/-- A set `s` of vertices of a graph `G` is *trivial* if the subgraph it
induces is empty or complete. -/
def IsTrivialSet {V : Type*} (G : SimpleGraph V) (s : Set V) : Prop :=
  G.IsIndepSet s ∨ G.IsClique s

/-- The historical Chen–Erdős claim (disproved): repeated degrees force a
trivial subgraph beating every `C log n`. -/
def conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n),
      (∀ d : ℕ, {v : Fin n | (G.neighborSet v).ncard = d}.ncard ≤ 2) →
      ((1 / 2 + ε) * (n : ℝ) <
        ((Set.range fun v : Fin n => (G.neighborSet v).ncard).ncard : ℝ)) →
      ∃ s : Set (Fin n), IsTrivialSet G s ∧
        (C * Real.log (n : ℝ) < (s.ncard : ℝ))

/-- Its disproof (companion). -/
def disprovedForm : Prop := ¬ conjecture

/-- Cambie–Chan–Hunter construction (established companion): a graph with
`3n/4` distinct degrees, each at most twice, whose trivial subgraphs are
all `O(log n)`. -/
def cambieChanHunter : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n),
    (∀ d : ℕ, {v : Fin n | (G.neighborSet v).ncard = d}.ncard ≤ 2) ∧
    (3 / 4 * (n : ℝ) ≤
      ((Set.range fun v : Fin n => (G.neighborSet v).ncard).ncard : ℝ)) ∧
    ∀ s : Set (Fin n), IsTrivialSet G s →
      ((s.ncard : ℝ) ≤ C * Real.log (n : ℝ))

/--
Claimed not to hold (unrefereed): The site answers 'no': the Cambie-Chan-Hunter construction has at least 3n/4
distinct degrees, each degree at most twice, and largest trivial subgraph O(log n). With eps =
1/8 and C equal to the O-constant, this refutes the Lean 'for every C, eventually a trivial set
of size > C log n'. The database status is 'disproved (Lean)', and the forum says the
construction was formalized. The 'much larger than log n' reading as 'beats every C log n' is
one the construction refutes under any reasonable reading. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: T. F. Bloom, Erdos
Problem #1037 (last edited 5 Mar 2026), https://www.erdosproblems.com/1037; Erdos Problems forum
thread 1037 (Cambie, Hunter, KoishiChan construction),
https://www.erdosproblems.com/forum/thread/1037; formal proof linked from formal-conjectures
erdos_1037,
https://github.com/plby/lean-proofs/blob/main/src/v4.29.1/ErdosProblems/Erdos1037.lean. Moved
from `OpenConjectures/GraphTheory/ErdosProblem1037`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GraphTheory.ErdosProblem1037Wanted
