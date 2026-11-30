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
# Erdős Problem 33
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Filter Set

namespace OpenConjectures.NumberTheory.ErdosProblem33

/-! Source record `FC-ErdosProblem33`, ported from FormalConjectures
`ErdosProblems/33.lean` (`theorem erdos_33.one_mem_lowerBounds` and its
`vanDoorn` variant) and checked against erdosproblems.com/33. The main
`⨅`-value question is omitted: its value is an unproved answer placeholder
with no statable content. Status: listed as open at erdosproblems.com (whether every eventual square
complement has normalized lower density greater than one); the current status is unknown (not independently reverified) as of 2026-10-05. Known bounds are
documented in the registry but are not declarations in this statement module. -/

/-- Every integer is `a + n^2` for some `a ∈ A`. -/
def AdditiveBasisCondition (A : Set ℕ) : Prop :=
  ∀ (k : ℕ), ∃ (n : ℕ) (a : ℕ), a ∈ A ∧ k = a + n ^ 2

/-- Every sufficiently large integer is `a + n^2` for some `a ∈ A`. -/
def EventualAdditiveBasisCondition (A : Set ℕ) : Prop :=
  ∃ N₀ : ℕ, ∀ k ≥ N₀, ∃ (n : ℕ) (a : ℕ), a ∈ A ∧ k = a + n ^ 2

/-- The open question: every eventual square complement has normalized lower
density strictly greater than one. -/
def conjecture : Prop :=
  ∀ A : Set ℕ, EventualAdditiveBasisCondition A →
    1 < atTop.liminf (fun N ↦ (A ∩ Icc 1 N).ncard / (√N : EReal))

end OpenConjectures.NumberTheory.ErdosProblem33
