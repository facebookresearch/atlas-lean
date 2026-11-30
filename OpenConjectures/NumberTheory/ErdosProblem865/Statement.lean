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
# Erdős Problem 865
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

open Filter
open scoped Asymptotics

namespace OpenConjectures.NumberTheory.ErdosProblem865

/-! Source record `FC-ErdosProblem865`, ported from FormalConjectures
`ErdosProblems/865.lean` and checked against erdosproblems.com/865.
Status: partially solved. The triple-sum threshold (Cipollini,
arXiv:2606.29361), the two-sum exact bound, and the Choi–Erdős–Szemerédi
upper bound are established; the Erdős–Sós asymptotic remains open for
`k ≥ 4`. -/

/-- Minimal size forcing `k` elements with all pairwise sums present. -/
noncomputable def f (N k : ℕ) : ℕ :=
  sInf {m | ∀ A ⊆ Finset.Icc 1 N, A.card ≥ m →
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A}

/-- Triple-sum `5/8` threshold (established). -/
def tripleSumThreshold : Prop :=
  ∃ C > 0, ∀ᶠ (N : ℕ) in atTop,
    ∀ A ⊆ Finset.Icc 1 N, A.card ≥ (5 / 8 : ℝ) * N + C →
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    a + b ∈ A ∧ a + c ∈ A ∧ b + c ∈ A

/-- Two-sum `N + 2` exact bound (established). -/
def twoSumExact : Prop :=
  ∀ N : ℕ,
    ∀ A ⊆ Finset.Icc 1 (2 * N), A.card ≥ N + 2 →
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b ∈ A

/-- The Erdős–Sós asymptotic for `f` (open). -/
def erdosSosAsymptotic : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    (fun N ↦ (f N k : ℝ)) ~[atTop] (fun N ↦ (1 / 2 : ℝ) *
      (1 + ∑ r ∈ Finset.Icc 1 (k - 2),
      (1 / 4 : ℝ) ^ r) * N)

/-- The Choi–Erdős–Szemerédi `(2/3 - ε)N` upper bound (established). -/
def choiErdosSzemerediBound : Prop :=
  ∀ (k : ℕ), 3 ≤ k →
    ∃ ε > 0, ∀ᶠ N in atTop, (f N k : ℝ) ≤ (2 / 3 - ε) * N

end OpenConjectures.NumberTheory.ErdosProblem865
