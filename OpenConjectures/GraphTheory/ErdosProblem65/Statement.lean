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
# Erdős Problem 65
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Circumference
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

open SimpleGraph

namespace OpenConjectures.GraphTheory.ErdosProblem65

/-! Source record `FC-ErdosProblem65`, ported from FormalConjectures
`ErdosProblems/65.lean` (`theorem erdos_65.parts.i-ii`) and checked against
erdosproblems.com/65. `cycleLengths` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `completeBipartiteGraph` and `Real.log` are
Mathlib's. The `answer(True)` wrapper on part i is elaborated to a direct
proposition; the `answer` placeholder wrapper on part ii is dropped. Status:
mixed (Gyárfás–Komlós–Szemerédi [GKS84] proved part i; part ii,
bipartite minimality, remains open). -/

/-- Cycle reciprocal sums grow like `log k` (part i, established). -/
def logGrowth : Prop :=
  ∃ c > (0 : ℝ), ∀ (k : ℝ) (_ : 0 < k),
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < n →
      Fintype.card V = n →
      (G.edgeSet.ncard : ℝ) = k * n →
      (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a) ≥ c * Real.log k

/-- The growth is minimal at bipartite graphs (part ii, open). -/
def bipartiteMinimality : Prop :=
  ∀ (k : ℝ) (_ : 0 < k),
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      0 < n →
      Fintype.card V = n →
      (G.edgeSet.ncard : ℝ) = k * n →
      ∀ (A B : Type) [Fintype A] [Fintype B],
        Fintype.card (A ⊕ B) = n →
        ((completeBipartiteGraph A B).edgeSet.ncard : ℝ) = k * n →
        (∑ᶠ a ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / a) ≤
          (∑ᶠ a ∈ G.cycleLengths, (1 : ℝ) / a)

end OpenConjectures.GraphTheory.ErdosProblem65
