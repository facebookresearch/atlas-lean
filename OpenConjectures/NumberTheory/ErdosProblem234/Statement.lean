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
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 234
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.PrimeGap

open Real Set
open scoped NNReal

@[expose] public section

namespace OpenConjectures.NumberTheory.ErdosProblem234

/-! Source record `FC-ErdosProblem234`, ported from FormalConjectures
`ErdosProblems/234.lean` (`theorem erdos_234`) and checked against
erdosproblems.com/234. -/

/-- `primeGap n` is the source gap `d_(n+1)`, so the source normalizes by
`log (n + 1)`. -/
def conjecture : Prop :=
  ∃ f : ℝ≥0 → ℝ, Continuous f ∧
    ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log ((n + 1 : ℕ) : ℝ) < c} (f c)

end OpenConjectures.NumberTheory.ErdosProblem234
