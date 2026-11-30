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
# Erdős Problem 168
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Basic
public import Mathlib.Topology.UniformSpace.Real

@[expose] public section

open Filter
open scoped Topology

namespace OpenConjectures.NumberTheory.ErdosProblem168

/-! Source record `FC-ErdosProblem168`, ported from FormalConjectures
`ErdosProblems/168.lean` (the non-ternary toolkit with its `rfl`
evaluations, the density question, and the proved limit-existence
theorem) and checked against erdosproblems.com/168. `Filter.limsup`,
`Irrational`, and `Tendsto` are Mathlib's. The upstream answer wrapper is
dropped; the tactic-heavy toolkit proofs are omitted. Status: listed as open at erdosproblems.com (parts.ii); the current status is unknown (not independently reverified) as of 2026-10-05. Limit existence (Graham–Spencer–Witsenhausen) and its explicit
series value over 3-smooth numbers are documented but not formalized here. -/

/-- Finite sets with no `n, 2n, 3n` triple. -/
def NonTernary (S : Finset ℕ) : Prop := ∀ n : ℕ, n ∉ S ∨ 2 * n ∉ S ∨ 3 * n ∉ S

open Classical in
/-- Non-ternary subsets of `{1, …, N}`. -/
def IntervalNonTernarySets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter
    fun S => ∀ n ∈ Finset.Icc 1 (N / 3 : ℕ), n ∉ S ∨ 2 * n ∉ S ∨ 3 * n ∉ S

/-- Largest non-ternary subset size. -/
abbrev F (N : ℕ) : ℕ := (IntervalNonTernarySets N).sup Finset.card

/-- Base evaluations. -/
theorem F_0 : F 0 = 0 := rfl

/-- Base evaluations. -/
theorem F_1 : F 1 = 1 := rfl

/-- Base evaluations. -/
theorem F_2 : F 2 = 2 := rfl

/-- Base evaluations. -/
theorem F_3 : F 3 = 2 := rfl

/-- The density question: the limit ratio is irrational (listed as open at
erdosproblems.com; current status unknown as of 2026-10-05). -/
def conjecture : Prop :=
  Irrational (atTop.limsup (fun N => (F N / N : ℝ)))

end OpenConjectures.NumberTheory.ErdosProblem168
