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
# Erdős Problem 1107
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import MathlibExt.NumberTheory.KFull

@[expose] public section

open Filter

namespace OpenConjectures.NumberTheory.ErdosProblem1107

/-! Source record `FC-ErdosProblem1107`, ported from FormalConjectures
`ErdosProblems/1107.lean` (`def SumOfRPowerful`, `theorem erdos_1107`,
`two`) and checked against erdosproblems.com/1107. `r`-fullness reuses
`MathlibExt Nat.IsKFull`. The general question is the conjectural target
`generalClaim`; the `r = 2` case settled by Heath-Brown [He88] is the
unregistered companion `heathBrownTwo`. Status: listed as open at erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- `n` is a sum of at most `r + 1` many `r`-full numbers. -/
def SumOfRPowerful (r n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ r + 1 ∧ (∀ x ∈ s, Nat.IsKFull r x) ∧ s.sum = n

/-- Every large integer is a sum of few powerful numbers (conjectural). -/
def generalClaim : Prop :=
  ∀ r ≥ 2, ∀ᶠ n in atTop, SumOfRPowerful r n

/-- The `r = 2` case (established by Heath-Brown; companion). -/
def heathBrownTwo : Prop :=
  ∀ᶠ n in atTop, SumOfRPowerful 2 n

end OpenConjectures.NumberTheory.ErdosProblem1107
