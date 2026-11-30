/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Erdős Problem 742
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace SimpleGraph

/-- Diameter 2, destroyed by deleting any single edge. -/
def IsDiameter2Critical {α : Type*} (G : SimpleGraph α) : Prop :=
  G.diam = 2 ∧ ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).diam ≠ 2

end SimpleGraph

namespace OpenConjectures.Combinatorics.ErdosProblem742

/-! Source record `FC-ErdosProblem742`, ported from FormalConjectures
`ErdosProblems/742.lean` (`def IsDiameter2Critical`,
`theorem erdos_742` and its `variants`) and checked against
erdosproblems.com/742. `test` lemmas with proofs are not ported.
Status: reduced to a finite check; the Plesník/Fan/Füredi bounds are
resolved. -/

/-- Diameter-2-critical graphs are sparse, with classical bounds. -/
def conjecture : Prop :=
  (∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    SimpleGraph.IsDiameter2Critical G →
      G.edgeSet.ncard ≤ (Fintype.card V) ^ 2 / 4) ∧
  (∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    SimpleGraph.IsDiameter2Critical G →
      (G.edgeSet.ncard : ℝ) <
        3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 8) ∧
  (∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    (Fintype.card V ≤ 24 ∨ Fintype.card V = 26) →
    SimpleGraph.IsDiameter2Critical G →
      G.edgeSet.ncard ≤ (Fintype.card V) ^ 2 / 4) ∧
  (∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    n₀ ≤ Fintype.card V → SimpleGraph.IsDiameter2Critical G →
      G.edgeSet.ncard ≤ (Fintype.card V) ^ 2 / 4)

end OpenConjectures.Combinatorics.ErdosProblem742
