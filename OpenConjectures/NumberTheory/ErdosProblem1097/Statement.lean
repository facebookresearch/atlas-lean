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
# Erdős Problem 1097
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Filter

namespace OpenConjectures.NumberTheory.ErdosProblem1097

/-! Source record `FC-ErdosProblem1097`, ported from FormalConjectures
`ErdosProblems/1097.lean` (`def CommonDifferencesThreeTermAP`, `theorem
erdos_1097`, `weaker`, `lower_bound`) and checked against
erdosproblems.com/1097. The historical positive `O(n^(3/2))` claim is
preserved as `threeHalvesBound` (disproved); its refutation and the
established quadratic upper and linear lower bounds are unregistered
companions. The still-open order-of-growth question is the separate
target `improvedExponent`. Status: partially solved (`threeHalvesBound`
refuted by Lemm [Le15] and AlphaEvolve [GGTW25]; the order of growth is
open, Katz–Tao [KaTa99]). -/

/-- Common differences of non-trivial three-term progressions in `A`. -/
def CommonDifferencesThreeTermAP (A : Finset ℤ) : Set ℤ :=
  {d : ℤ | d ≠ 0 ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b - a = d ∧ c - b = d}

/-- The historical `O(n^(3/2))` claim (disproved). -/
def threeHalvesBound : Prop :=
  ∃ C > (0 : ℝ), ∀ (A : Finset ℤ),
    (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ (3 / 2 : ℝ)

/-- Its refutation (companion). -/
def refutedThreeHalves : Prop := ¬ threeHalvesBound

/-- The established quadratic upper bound (companion). -/
def quadraticUpper : Prop :=
  ∀ A, (CommonDifferencesThreeTermAP A).ncard ≤ A.card ^ 2

/-- The established linear lower bound (companion). -/
def linearLower : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∃ (A : Finset ℤ),
    A.card = n ∧ c * (n : ℝ) ≤ (CommonDifferencesThreeTermAP A).ncard

/-- Some exponent below the Katz–Tao `11/6` upper bound holds (open). -/
def improvedExponent : Prop :=
  ∃ c : ℝ, 1 < c ∧ c < 11 / 6 ∧ ∃ C > (0 : ℝ), ∀ (A : Finset ℤ),
    (CommonDifferencesThreeTermAP A).ncard ≤ C * (A.card : ℝ) ^ c

end OpenConjectures.NumberTheory.ErdosProblem1097
