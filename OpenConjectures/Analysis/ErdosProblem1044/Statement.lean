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
# Erdős Problem 1044
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Order.Bounds.Basic

@[expose] public section

open Polynomial MeasureTheory ENNReal

namespace OpenConjectures.Analysis.ErdosProblem1044

/-! Source record `FC-ErdosProblem1044`, ported from FormalConjectures
`ErdosProblems/1044.lean` (`theorem erdos_1044` and its three variants)
and checked against erdosproblems.com/1044. `IsAdmissible` and the
Hausdorff length (cf. Erdos1041) are inlined. Status: partially solved
(Tang). The
verbatim-duplicated `IsGLB` conjunct is removed; the infimum claim is
`infimumIsTwo` (established), Tang's fixed-degree suggestion is the open
target `fixedDegreeLeast`, and its settled `n = 1, 2` cases are
`degreeOneTwoLeast` (established). -/

/-- Admissible polynomials: monic-up-to-roots products inside the disk. -/
def IsAdmissible (f : ℂ[X]) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) ∧ f = ∏ i, (X - C (z i))

/-- One-dimensional Hausdorff length (FC-only helper, inlined). -/
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

/-- Maximal boundary-component length. -/
noncomputable def maxBoundaryLength (f : ℂ[X]) : ℝ≥0∞ :=
  ⨆ z ∈ {w : ℂ | ‖f.eval w‖ < 1},
    length (frontier (connectedComponentIn {w : ℂ | ‖f.eval w‖ < 1} z))

/-- The infimum of the maximal boundary-component length is `2`
(established). -/
def infimumIsTwo : Prop :=
  IsGLB {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ maxBoundaryLength f = L} 2

/-- Tang's suggestion: at fixed degree the infimum is attained by
`X ^ n - 1` (open). -/
def fixedDegreeLeast : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n),
    IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
      (maxBoundaryLength (X ^ n - 1))

/-- Tang's suggestion for `n = 1, 2` (established). -/
def degreeOneTwoLeast : Prop :=
  ∀ (n : ℕ) (_hn : n = 1 ∨ n = 2),
    IsLeast {L : ℝ≥0∞ | ∃ f : ℂ[X], IsAdmissible f ∧ f.natDegree = n ∧ maxBoundaryLength f = L}
      (maxBoundaryLength (X ^ n - 1))

end OpenConjectures.Analysis.ErdosProblem1044
