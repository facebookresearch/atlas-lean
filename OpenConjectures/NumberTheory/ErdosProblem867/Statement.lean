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
# Erdős Problem 867
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section

open Filter

namespace OpenConjectures.NumberTheory.ErdosProblem867

/-! Source record `FC-ErdosProblem867`, ported from FormalConjectures
`ErdosProblems/867.lean` and checked against erdosproblems.com/867.
Status: mixed (Freud [Fr93]; Coppersmith–Phillips [CoPh96];
formalized in Lean). The `N/2 + C` upper bound is disproved; the five
surrounding bounds/constructions are established. -/

/-- No interval-sum of consecutive elements lands back in `A`. -/
def ConsecutiveSumFree (A : Finset ℕ) : Prop :=
  ∀ m n : ℕ, 2 ≤ (Finset.Icc m n ∩ A).card → (∑ a ∈ Finset.Icc m n ∩ A, a) ∉ A

/-- The `N/2 + C` upper bound (disproved). -/
def mainBound : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
    (A.card : ℝ) ≤ (N : ℝ) / 2 + C

/-- Its disproof (companion). -/
def disprovedMain : Prop := ¬ mainBound

/-- `N/2 - C` construction (established). -/
def constructionHalf : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
    ((N : ℝ) / 2 - C ≤ (A.card : ℝ))

/-- `(2/3 + ε)N` upper bound (established). -/
def upperTwoThirds : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    ConsecutiveSumFree A → (A.card : ℝ) ≤ (2 / 3 + ε) * (N : ℝ)

/-- `(19/36 - ε)N` construction (established). -/
@[nolint defsWithUnderscore]
def construction19_36 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ A ⊆ Finset.Icc 1 N,
    ConsecutiveSumFree A ∧
    (((19 / 36 : ℝ) - ε) * (N : ℝ) ≤ (A.card : ℝ))

/-- `13N/24 - C` construction (established). -/
@[nolint defsWithUnderscore]
def construction13_24 : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A ∧
    ((13 / 24 : ℝ) * (N : ℝ) - C ≤ (A.card : ℝ))

/-- Refined `(2/3 - 1/512)N + log N` upper bound (established). -/
def upperRefined : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N, ConsecutiveSumFree A →
    (A.card : ℝ) ≤ (2 / 3 - 1 / 512) * (N : ℝ) + Real.log (N : ℝ)

end OpenConjectures.NumberTheory.ErdosProblem867
