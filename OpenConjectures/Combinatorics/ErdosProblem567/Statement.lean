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
Historical source status: unknown; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 567
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Order.Filter.Basic

@[expose] public section

open scoped Finset
open SimpleGraph

namespace OpenConjectures.Combinatorics.ErdosProblem567

/-! Source record `FC-ErdosProblem567`, ported from FormalConjectures
`ErdosProblems/567.lean` (`theorem erdos_567.parts.i-iii`) and checked against
erdosproblems.com/567. `hypercubeGraph` and `IsRamseySizeLinear` are MathlibExt's
(ported from FC's `FormalConjecturesForMathlib`); `completeBipartiteGraph`,
`cycleGraph`, and `edge` are Mathlib's. Upstream placeholder answer wrappers are
dropped. Status: listed as open in erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- `Q₃`, the 3-dimensional hypercube graph. -/
abbrev Q3 : SimpleGraph (Fin 3 → Bool) := hypercubeGraph 3

/-- `K₃,₃`, the complete bipartite graph with partition sizes 3, 3. -/
def K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

/-- `H₅`: `C₅` with two vertex-disjoint chords. -/
def H5 : SimpleGraph (Fin 5) :=
  .cycleGraph 5 ⊔ .edge 0 2 ⊔ .edge 1 3

/-- `Q₃`, the 3-dimensional hypercube graph, is Ramsey size linear. -/
def hypercubeConjecture : Prop :=
  IsRamseySizeLinear Q3

/-- `K₃,₃` is Ramsey size linear. -/
def completeBipartiteConjecture : Prop :=
  IsRamseySizeLinear K33

/-- `H₅`, the 5-cycle with two vertex-disjoint chords, is Ramsey size linear. -/
def chordedFiveCycleConjecture : Prop :=
  IsRamseySizeLinear H5

end OpenConjectures.Combinatorics.ErdosProblem567
