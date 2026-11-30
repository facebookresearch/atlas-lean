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
# Erdős Problem 1084
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import MathlibExt.Geometry.Metric
public import MathlibExt.Topology.MetricSpace.MetricSeparated

@[expose] public section

open Filter
open scoped Finset

namespace OpenConjectures.Geometry.ErdosProblem1084

/-! Source record `FC-ErdosProblem1084`, ported from FormalConjectures
`ErdosProblems/1084.lean` (`noncomputable def f`, `theorem
erdos_1084.variants.upper_d1`, `easy_upper_d2`, `upper_d2`,
`triangular_optimal_d2`, `upper_lower_d3`) and checked against
erdosproblems.com/1084. The `answer` placeholders are dropped (`ℝ^d`
unfolds to `EuclideanSpace ℝ (Fin d)`); `Metric.IsSeparated'` and
`unitDistNum` reuse the shared `MathlibExt` APIs. Harborth's proved
triangular-lattice formula is an established target (with its general
`⌊3n - √(12n-3)⌋` form); the 3D lower bound is open. Status: mixed. -/

/-- The maximal unit-distance pairs of `n` 1-separated points in `ℝ^d`. -/
noncomputable def f (d n : ℕ) : ℕ :=
  ⨆ (s : Finset (EuclideanSpace ℝ (Fin d))) (_ : s.card = n)
    (_ : Metric.IsSeparated' 1 (s : Set (EuclideanSpace ℝ (Fin d)))),
    unitDistNum s

/-- The exact 1D formula (established). -/
def d1Formula : Prop :=
  ∀ (n : ℕ), f 1 n = n - 1

/-- The basic 2D bound (established). -/
def d2Basic : Prop :=
  ∀ (n : ℕ), n ≠ 0 → f 2 n < 3 * n

/-- Erdős's 2D bound with the `√n` savings term (established). -/
def erdosD2Bound : Prop :=
  ∃ c > (0 : ℝ), ∀ n > 0, f 2 n < 3 * n - c * Real.sqrt n

/-- Harborth's triangular-lattice values (established). -/
def harborthFormula : Prop :=
  ∀ (n : ℕ), f 2 (3 * n ^ 2 + 3 * n + 1) = 9 * n ^ 2 + 3 * n

/-- Harborth's general 2D formula (established). -/
def harborthGeneral : Prop :=
  ∀ (n : ℕ), 2 ≤ n → f 2 n = ⌊3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)⌋₊

/-- Erdős's claimed 3D lower bound (open). -/
def d3LowerBound : Prop :=
  ∃ c₁ : ℝ, ∀ᶠ n in atTop,
    6 * n - c₁ * n ^ (2 / 3 : ℝ) ≤ f 3 n

/-- The 3D upper bound (established). -/
def d3UpperBound : Prop :=
  ∃ c₂ > (0 : ℝ), ∀ᶠ n in atTop,
    f 3 n ≤ 6 * n - c₂ * n ^ (2 / 3 : ℝ)

end OpenConjectures.Geometry.ErdosProblem1084
