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
# Erdős Problem 835
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Johnson
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace OpenConjectures.Combinatorics.ErdosProblem835

/-! Source record `FC-ErdosProblem835`, ported from FormalConjectures
`ErdosProblems/835.lean` and checked against erdosproblems.com/835.
The statement reuses MathlibExt's canonical Johnson graph.
Placeholder answer wrappers and known special cases are omitted from the conjecture target.
Status: listed as open in erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- Does some `J(2k,k)`, with `k > 2`, attain the known lower bound `k + 1`? -/
def conjecture : Prop :=
  ∃ k > 2, (SimpleGraph.johnsonGraph (2 * k) k).chromaticNumber = k + 1

end OpenConjectures.Combinatorics.ErdosProblem835
