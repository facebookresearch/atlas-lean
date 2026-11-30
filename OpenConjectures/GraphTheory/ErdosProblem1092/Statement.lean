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
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 1092
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Cast.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Filter
open scoped Asymptotics

namespace OpenConjectures.GraphTheory.ErdosProblem1092

/-! Source record `FC-ErdosProblem1092`, ported from FormalConjectures
`ErdosProblems/1092.lean` (`noncomputable def f`, `theorem
f_asymptotic_2`, `f_asymptotic_general`) and checked against
erdosproblems.com/1092. The source's `≫` growth claims are the historical
positive targets `f2Growth` (`r = 2`) and `generalGrowth` (all `r ≥ 2`),
with `≫` restated as reversed big-O (`n = O(f_r(n))`); Rödl's strong
little-o refutations are the unregistered companions `rodlRefutationF2`
and `rodlRefutationGeneral`. The historical problem was refuted by Rödl
[Ro82], but the fixed-size scalar encoding below degenerates to zero and
does not encode the source's simultaneous deletion budgets. The original
propositions are retained pending a source-fidelity repair; this file does
not contain proofs of the named companions. -/

open Classical in
/-- `f r m` is the largest feasible deletion budget for `m`-vertex
subgraphs. The explicit edge-count bound makes the supremum finite, and the
`m ≤ n` guard excludes ambient graphs too small to contain such a subgraph. -/
noncomputable def f (r m : ℕ) : ℕ :=
  sSup {k : ℕ |
    k ≤ m.choose 2 ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), m ≤ n →
      (∀ H : SimpleGraph.Subgraph G, Fintype.card H.verts = m →
        ∃ E : Finset (Sym2 H.verts),
          E ⊆ H.coe.edgeFinset ∧ E.card ≤ k ∧
          SimpleGraph.chromaticNumber (H.coe.deleteEdges E) ≤ (r : ℕ∞)) →
      SimpleGraph.chromaticNumber G ≤ (r + 1 : ℕ∞)}

/-- The historical `r = 2` growth claim: `f₂(n) ≫ n`
(disproved). -/
def f2Growth : Prop :=
  (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (f 2 n : ℝ))

/-- The historical general growth claim: `f_r(n) ≫_r n` for all `r ≥ 2`
(disproved). -/
def generalGrowth : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (f r n : ℝ))

/-- Rödl's strong refutation for `r = 2`: `f₂(n) = o(n)` (companion). -/
def rodlRefutationF2 : Prop :=
  (fun n : ℕ => (f 2 n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))

/-- Rödl's strong refutation for all `r ≥ 2`: `f_r(n) = o(n)`
(companion). -/
def rodlRefutationGeneral : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (fun n : ℕ => (f r n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))

end OpenConjectures.GraphTheory.ErdosProblem1092
