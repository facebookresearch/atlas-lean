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
# Erdős Problem 551
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

open SimpleGraph

namespace OpenConjectures.Combinatorics.ErdosProblem551

/-! Source record `FC-ErdosProblem551`, ported from FormalConjectures
`ErdosProblems/551.lean` and checked against erdosproblems.com/551.
`graphPairRamsey` is MathlibExt's; `cycleGraph` and `completeGraph` are
Mathlib's. Status: decidable up to a finite check; the sufficiently-large
case is an external result of Keevash, Long, and Skokan [KLS21]. -/

/-- The remaining finite-check conjecture `R(Cₖ,Kₙ) = (k-1)(n-1)+1`. -/
def conjecture : Prop :=
  ∀ (k n : ℕ), 3 ≤ n → n ≤ k → ¬(n = 3 ∧ k = 3) →
    graphPairRamsey (cycleGraph k) (completeGraph (Fin n)) = (k - 1) * (n - 1) + 1

end OpenConjectures.Combinatorics.ErdosProblem551
