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
Historical source status: unknown; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 1137
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import MathlibExt.NumberTheory.PrimeGap

@[expose] public section

open Filter
open scoped Topology

namespace OpenConjectures.NumberTheory.ErdosProblem1137

/-! Source record `FC-ErdosProblem1137`, ported from FormalConjectures
`ErdosProblems/1137.lean` (`theorem erdos_1137`) and checked against
erdosproblems.com/1137. The source answer wrapper is dropped;
`primeGap` reuses `MathlibExt.NumberTheory.PrimeGap`. Status: listed as open at erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- Maximal products of consecutive prime gaps are negligible against
squared maximal gaps. -/
def conjecture : Prop :=
  Tendsto (fun x ↦
    (((Finset.range x).sup (fun n ↦ (primeGap n) * (primeGap (n - 1))) : ℕ) : ℝ) /
    (((Finset.range x).sup primeGap : ℕ) : ℝ) ^ 2) atTop (𝓝 0)

end OpenConjectures.NumberTheory.ErdosProblem1137
