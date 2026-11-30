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
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Bateman–Horn conjecture
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import OpenConjectures.NumberTheory.BatemanHornConjecture.Helper.Basic

@[expose] public section

namespace OpenConjectures.NumberTheory.BatemanHornConjecture

open scoped Polynomial

/-! Source record `FC-BatemanHornConjecture`, ported from FormalConjectures
`Wikipedia/BatemanHornConjecture.lean`. Bateman and Horn (1962) formulate the
asymptotic density of simultaneous prime values of polynomial families. -/

/-- The Bateman–Horn conjecture: simultaneous prime values are asymptotic to
`C / D * x / (log x)^k`. -/
def bateman_horn_conjecture : Prop :=
  ∀ (polys : Finset ℤ[X])
    (_h_nonempty : polys.Nonempty)
    (_h_irreducible : ∀ f ∈ polys, Polynomial.BunyakovskyCondition f)
    (_h_compat : Polynomial.SchinzelCondition polys),
    ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto (BatemanHornPartialProduct polys) Filter.atTop
        (nhds C) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun x : ℝ => (CountSimultaneousPrimes polys x : ℝ))
        (fun x : ℝ =>
          C / DegreesProduct polys * x / (Real.log x) ^ polys.card)

end OpenConjectures.NumberTheory.BatemanHornConjecture
