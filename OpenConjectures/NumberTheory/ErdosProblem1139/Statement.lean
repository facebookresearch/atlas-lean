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
# Erdős Problem 1139
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Nat Filter

open scoped ArithmeticFunction.Omega

namespace OpenConjectures.NumberTheory.ErdosProblem1139

/-! Source record `FC-ErdosProblem1139`, ported from FormalConjectures
`ErdosProblems/1139.lean` (`theorem erdos_1139`) and checked against
erdosproblems.com/1139. `Nat.nth` and `ArithmeticFunction.cardFactors`
(`Ω`) are Mathlib's. The source answer wrapper is dropped. Status: listed as open at erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- Gaps between integers with at most two prime factors are unbounded on a log scale. -/
def conjecture : Prop :=
  letI u := Nat.nth (fun n ↦ 0 < n ∧ Ω n ≤ 2)
  atTop.limsup (fun k : ℕ ↦ (((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : EReal)) = ⊤

end OpenConjectures.NumberTheory.ErdosProblem1139
