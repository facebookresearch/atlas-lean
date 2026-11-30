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
# Erdős Problem 1104
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Filter

namespace OpenConjectures.GraphTheory.ErdosProblem1104

/-! Source record `FC-ErdosProblem1104`, ported from FormalConjectures
`ErdosProblems/1104.lean` (`noncomputable def triangleFreeMaxChromatic`,
`theorem erdos_1104.variants.lower`, `upper`) and checked against
erdosproblems.com/1104. The constant-factor bounds are established
companions; the exact-asymptotics question is the open target
`exactConstant`. Status: open (Hefty–Horn–King–Pfender [HHKP25];
Davies–Illingworth [DaIl22]). -/

/-- Maximum chromatic number of a triangle-free graph on `n` vertices. -/
noncomputable def triangleFreeMaxChromatic (n : ℕ) : ℕ :=
  sSup {χ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = χ}

/-- The Hefty–Horn–King–Pfender lower bound (established companion). -/
def lowerBoundHHKP : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (1 - ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))
      ≤ (triangleFreeMaxChromatic n : ℝ)

/-- The Davies–Illingworth upper bound (established companion). -/
def upperBoundDI : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (triangleFreeMaxChromatic n : ℝ)
      ≤ (2 + ε) * Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))

/-- The normalized chromatic number converges to a positive constant
(open). -/
def exactConstant : Prop :=
  ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    |(triangleFreeMaxChromatic n : ℝ) /
      (Real.sqrt (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) - c| < ε

end OpenConjectures.GraphTheory.ErdosProblem1104
