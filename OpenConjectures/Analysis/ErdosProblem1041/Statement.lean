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
# Erdős Problem 1041
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

open Polynomial MeasureTheory ENNReal

namespace OpenConjectures.Analysis.ErdosProblem1041

/-! Source record `FC-ErdosProblem1041`, ported from FormalConjectures
`ErdosProblems/1041.lean` (the component lemma and `theorem erdos_1041`)
and checked against erdosproblems.com/1041. A problem of Erdős, Herzog,
and Piranian [EHP58], who proved the component lemma. Status: open
(FALSIFIABLE). The component lemma is the unregistered established
companion `componentLemma`; the short-path question is the open target
`shortPath`. -/

/-- One-dimensional Hausdorff length (FC-only helper, inlined). -/
noncomputable def length (s : Set ℂ) : ℝ≥0∞ := μH[1] s

open scoped Classical in
/-- The Erdős–Herzog–Piranian component lemma (established companion):
the sublevel set always has a connected component containing two roots. -/
def componentLemma : Prop :=
  ∀ (n : ℕ) (f : ℂ[X]) (_hn : n ≥ 2) (_hnum : f.natDegree = n)
    (_h_monic : f.Monic) (_h : f.rootSet ℂ ⊆ Metric.ball 0 1),
    ∃ C, C ⊆ {z | ‖f.eval z‖ < 1} ∧ IsConnected C ∧
      2 ≤ (f.roots.filter (· ∈ C)).card

open scoped Classical in
/-- The short-path conjecture (open): two roots are joined by a path of
length less than `2` inside the sublevel set. -/
def shortPath : Prop :=
  ∀ (n : ℕ) (f : ℂ[X]) (_hn : n ≥ 2) (_hnum : f.natDegree = n)
    (_h_monic : f.Monic) (_h : f.rootSet ℂ ⊆ Metric.ball 0 1),
    ∃ (z₁ z₂ : ℂ) (_h : ({z₁, z₂} : Multiset ℂ) ≤ f.roots) (γ : Path z₁ z₂),
      Set.range γ ⊆ { z : ℂ | ‖f.eval z‖ < 1 } ∧ length (Set.range γ) < 2

end OpenConjectures.Analysis.ErdosProblem1041
