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
# Erdős Problem 1068
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Aleph
public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex
public import MathlibExt.Combinatorics.SimpleGraph.Connectivity

open Cardinal SimpleGraph
open scoped Cardinal

@[expose] public section

namespace OpenConjectures.Combinatorics.ErdosProblem1068

/-! Source record `FC-ErdosProblem1068`, ported from FormalConjectures
`ErdosProblems/1068.lean` (`theorem erdos_1068`) and checked against
erdosproblems.com/1068. -/

def conjecture : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
    ∃ s : Set V, s.Countable ∧ InfinitelyConnected (G.induce s)

end OpenConjectures.Combinatorics.ErdosProblem1068
