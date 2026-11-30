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
Adapted from epoch-research/LeanOpenProblems, google-deepmind/formal-conjectures.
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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Author: @toskua; automated assistance
-/
/- # Written-on-the-Wall II graph conjecture 316 -/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

-- Inlined helpers from formal-conjectures `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/GraphConjectures/WellTotallyDominated.lean` @67338a15;
-- dependency of the ported statement, not part of it.
section
variable {α : Type*} [Fintype α] [DecidableEq α]

namespace SimpleGraph

def IsTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  ∀ v : α, ∃ w ∈ S, G.Adj v w

def IsMinimalTotalDominatingSet (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Prop :=
  IsTotalDominatingSet G S ∧
  ∀ T : Finset α, T ⊂ S → ¬IsTotalDominatingSet G T

def IsWellTotallyDominated (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ S T : Finset α,
    IsMinimalTotalDominatingSet G S →
    IsMinimalTotalDominatingSet G T →
    S.card = T.card

noncomputable def pendantVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter (fun v => G.degree v = 1)

end SimpleGraph

end

-- Inlined helpers from formal-conjectures
-- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/GraphConjectures/Invariants.lean`
-- @67338a15;
-- dependency of the ported statement, not part of it.
section
variable {α : Type*} [Fintype α] [DecidableEq α]

namespace SimpleGraph

noncomputable def averageDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℚ  :=
  (∑ v, (G.degree v : ℚ)) / (Fintype.card α : ℚ)

end SimpleGraph

end

/-!
# Written on the Wall II - Conjecture 316

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of
Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace OpenConjectures.GraphTheory.WrittenOnWallGraph316

/-! Source record `LOP-WrittenOnWallGraph316`, ported from LeanOpenProblems
(fc100open:Sources/WrittenOnTheWallII/GraphConjecture316.lean; isolated 1 file(s)) with
theorem-to-def conversion only. -/

set_option linter.unusedVariables false in
/--
WOWII [Conjecture 316](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

Let `G` be a simple connected graph and let `P` denote the set of pendant vertices
(vertices of degree 1). If `|P| ≥ deg_avg(G)`, then `G` is well totally dominated,
where `deg_avg(G)` is the average degree of `G`.
-/
def conjecture316 (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h : (averageDegree G : ℚ) ≤ (pendantVertices G).card) : Prop := IsWellTotallyDominated G

end OpenConjectures.GraphTheory.WrittenOnWallGraph316
