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
# Erdős Problem 798
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

open Filter
open scoped Asymptotics

namespace OpenConjectures.Geometry.ErdosProblem798

/-! Source record `FC-ErdosProblem798`, ported from FormalConjectures
`ErdosProblems/798.lean` and checked against erdosproblems.com/798.
The upstream `answer(True)` is dropped. Status: resolved true by Alon
[Al91]. This module states the bounds but does not prove them; a pinned
external Lean proof of the upper bound is linked in the registry. -/

/-- The grid `{1, …, n}^2` as plane points. -/
def gridPoints (n : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∃ i j : ℕ, 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧
    p = ((i : ℝ), (j : ℝ))}

/-- `S` meets the grid so that pair-lines cover the whole grid. -/
def IsLineCover (n : ℕ) (S : Set (ℝ × ℝ)) : Prop :=
  S ⊆ gridPoints n ∧
    ∀ x ∈ gridPoints n, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
      Collinear ℝ ({p, q, x} : Set (ℝ × ℝ))

/-- Minimum line-cover size over the `n`-grid. -/
noncomputable def t (n : ℕ) : ℕ :=
  sInf {k | ∃ S : Set (ℝ × ℝ), IsLineCover n S ∧ S.ncard = k}

/-- Line-cover growth: little-o, with the Erdős–Purdy/Alon bounds. -/
def conjecture : Prop :=
  ((fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) ∧
  ((fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) =O[atTop] (fun n : ℕ => (t n : ℝ))) ∧
  ((fun n : ℕ => (t n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) * Real.log n))

end OpenConjectures.Geometry.ErdosProblem798
