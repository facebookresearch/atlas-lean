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
# Erdős Problem 1192
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Count
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

open Nat Filter Finset Set

open scoped Asymptotics BigOperators

namespace OpenConjectures.NumberTheory.ErdosProblem1192

/-! Source record `FC-ErdosProblem1192`, ported from FormalConjectures
`ErdosProblems/1192.lean` (`theorem erdos_1192`, its Rényi/Ruzsa
variants, and the four test theorems) and checked against
erdosproblems.com/1192. The thin-basis question is the open target
`thinBasis`; the Erdős–Rényi and Ruzsa `r = 2` cases are unregistered
companions (both established). The `f_r` sanity checks are proved in
`Results/RepresentationChecks`. Status: open (main). -/

/-- `f_r(n)`: representations of `n` as a sum of `r` elements of `A`. -/
@[nolint defsWithUnderscore]
noncomputable def f_r (A : Set ℕ) (r n : ℕ) : ℕ :=
  { v : Fin r → ℕ | (∀ i, v i ∈ A) ∧ ∑ i, v i = n }.ncard

open scoped Classical in
/-- Thin bases of every order with square-summable representation counts
(open). -/
def thinBasis : Prop :=
  ∀ r ≥ 2, ∃ A : Set ℕ,
    (∀ᶠ n in atTop, f_r A r n > 0) ∧
    (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
      (fun (x : ℕ) ↦ (x : ℝ))

open scoped Classical in
/-- The Erdős–Rényi square-sum with density `≫ x^{1/r}` (companion,
established). -/
def erdosRenyi : Prop :=
  ∀ r ≥ 2, ∃ A : Set ℕ,
    ((fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A r n : ℝ) ^ 2) =O[atTop]
      (fun (x : ℕ) ↦ (x : ℝ))) ∧
    ((fun (x : ℕ) ↦ (x : ℝ) ^ (1 / (r : ℝ))) =O[atTop]
      (fun (x : ℕ) ↦ (count (· ∈ A) x : ℝ)))

open scoped Classical in
/-- The `r = 2` case (established by Ruzsa [Ru90]; companion). -/
def ruzsaTwo : Prop :=
  ∃ A : Set ℕ,
    (∀ᶠ n in atTop, f_r A 2 n > 0) ∧
    (fun (x : ℕ) ↦ ∑ n ∈ range (x + 1), (f_r A 2 n : ℝ) ^ 2) =O[atTop]
      (fun (x : ℕ) ↦ (x : ℝ))

end OpenConjectures.NumberTheory.ErdosProblem1192
