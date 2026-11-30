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

/- # Written-on-the-Wall II graph conjecture 327 -/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import OpenConjectures.GraphTheory.WrittenOnWallGraph316.Statement
@[expose] public section

-- Domination helpers (`SimpleGraph.IsDominating`, `SimpleGraph.dominationNumber`,
-- `SimpleGraph.indepDominationNumber`) are reused from the canonical MathlibExt
-- API (previously inlined from formal-conjectures
-- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/GraphConjectures/Domination.lean`
-- @67338a15).

-- Shared helpers (`SimpleGraph.IsTotalDominatingSet`, `IsMinimalTotalDominatingSet`,
-- `IsWellTotallyDominated`) are imported from
-- `OpenConjectures.GraphTheory.WrittenOnWallGraph316.Statement`
-- (see that module for provenance).

/-!
# Written on the Wall II - Conjecture 327

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of
Graffiti.pc](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)
-/

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace OpenConjectures.GraphTheory.WrittenOnWallGraph327

/-! Source record `LOP-WrittenOnWallGraph327`, ported from LeanOpenProblems
(fc100open:Sources/WrittenOnTheWallII/GraphConjecture327.lean; isolated 1 file(s)) with
theorem-to-def conversion only. -/

set_option linter.unusedVariables false in
/--
WOWII [Conjecture 327](http://cms.dt.uh.edu/faculty/delavinae/research/wowII/)

Let `G` be a simple connected graph. If `3 · γ(G) = γ_i(G)`, then `G` is well
totally dominated, where `γ(G)` is the domination number of `G` and `γ_i(G)` is
the independent domination number of `G`.
-/
def conjecture327 (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (h : 3 * G.dominationNumber = G.indepDominationNumber) : Prop := IsWellTotallyDominated G

end OpenConjectures.GraphTheory.WrittenOnWallGraph327
