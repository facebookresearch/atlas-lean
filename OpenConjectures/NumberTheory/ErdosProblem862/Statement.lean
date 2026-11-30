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
# Erdős Problem 862
-/
module

public import MathlibExt.Combinatorics.Additive.Sidon
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

open Filter
open scoped Asymptotics

namespace OpenConjectures.NumberTheory.ErdosProblem862

/-! Source record `FC-ErdosProblem862`, ported from FormalConjectures
`ErdosProblems/862.lean` and checked against erdosproblems.com/862.
`Set.IsSidon` is MathlibExt's. Status: mixed (Saxton–Thomason [SaTh15];
formalized in Lean). The little-o question is answered negatively; the
two lower bounds hold. -/

/-- Maximal Sidon sets in `{1, …, N}`. -/
def IsMaximalSidonSetIn (A : Set ℕ) (N : ℕ) : Prop :=
  A ⊆ Set.Icc 1 N ∧ Set.IsSidon A ∧
    ∀ ⦃x : ℕ⦄, x ∈ Set.Icc 1 N → x ∉ A → ¬ Set.IsSidon (A ∪ {x})

/-- Number of maximal Sidon subsets of `{1, …, N}`. -/
noncomputable def numMaximalSidonSets (N : ℕ) : ℕ :=
  {A : Finset ℕ | A ⊆ Finset.Icc 1 N ∧ IsMaximalSidonSetIn (A : Set ℕ) N}.ncard

/-- The log maximal-Sidon count is little-o of `√N` (disproved). -/
def littleOClaim : Prop :=
  (fun N : ℕ => Real.logb 2 (numMaximalSidonSets N : ℝ)) =o[atTop]
    (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ))

/-- The negation of the little-o claim (companion recording the
Saxton–Thomason refutation). -/
def disprovedLittleO : Prop := ¬ littleOClaim

/-- Exponential-in-`N^c` lower bound (established). -/
def lowerBoundExp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (2 : ℝ) ^ ((N : ℝ) ^ c) < (numMaximalSidonSets N : ℝ)

/-- Subexponential `2^{(0.16-ε)√N}` lower bound (established). -/
def lowerBoundSqrt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (2 : ℝ) ^ (((0.16 : ℝ) - ε) * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ (numMaximalSidonSets N : ℝ)

end OpenConjectures.NumberTheory.ErdosProblem862
