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
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Meta's notice covers integration and adaptation changes only.
The original upstream code retains its notices and license terms.
Mathematical-source prose is comparison evidence kept separately.
-/

module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Weighted cubic, quartic and quintic sums

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://oeis.org/A271099
* https://oeis.org/A271099/b271099.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_271099_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a271099_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/271099_dfd28216.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271099_a5151d27.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271099_dfd28216.lean
-/

namespace OpenConjectures.NumberTheory.OeisA271099

open Nat Int Finset
open scoped BigOperators

/-- The displayed source representation count, using the indicated finite search bounds. -/
def weightedCubicRepresentationCount (n : ℕ) : ℕ :=
  let R := range (n + 1)
  Finset.sum R fun u =>
  Finset.sum R fun v =>
  Finset.sum R fun x =>
  Finset.sum R fun y =>
  Finset.sum R fun z =>
    if u ≤ v ∧ x ≤ y ∧ u ^ 3 + v ^ 3 + 2 * x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 = n then
      1
    else
      0
/-- The explicit source coefficient budget 2^k + floor((3/2)^k) − 2 for k > 2. -/
def waringCoefficientBudget (k : ℕ) : ℕ :=
  2 ^ k + 3 ^ k / 2 ^ k - 2
/-- An independent source clause over the displayed integer domain and hypotheses. -/
def weightedCubicUniversality : Prop :=
  ∀ n : ℕ, weightedCubicRepresentationCount n > 0

/-- The source singleton classification with its stated domain and exceptions. -/
def weightedCubicSingletonClassification : Prop :=
  ∀ n : ℕ, weightedCubicRepresentationCount n = 1 ↔ n ∈ ({0, 1, 10, 14, 15, 17, 22, 38, 39, 45,
  47, 50, 52, 76, 102, 103, 188, 295, 366, 534} : Set ℕ)

/-- An independent source clause over the displayed integer domain and hypotheses. -/
def weightedQuarticUniversality : Prop :=
  ∀ n : ℕ, ∃ s t u v x y z : ℕ, n = s ^ 4 + t ^ 4 + 2 * u ^ 4 + 2 * v ^ 4 + 3 * x ^ 4 + 3 * y ^ 4
  + 7 * z ^ 4

/-- An independent source clause over the displayed integer domain and hypotheses. -/
def weightedQuinticUniversality : Prop :=
  ∀ n : ℕ, ∃ r s t u v w x y z : ℕ, n = r ^ 5 + s ^ 5 + t ^ 5 + u ^ 5 + 2 * v ^ 5 + 4 * w ^ 5 + 6
  * x ^ 5 + 9 * y ^ 5 + 12 * z ^ 5

/-- An independent source clause over the displayed integer domain and hypotheses. -/
def weightedPowerCoefficientBudgetUniversality : Prop :=
  ∀ k : ℕ, 2 < k → ∃ c : Fin (2 * k - 1) → ℕ, (∀ i, 0 < c i) ∧ Set.range (fun x : Fin (2 * k - 1)
  → ℕ => ∑ i, c i * (x i) ^ k) = Set.univ ∧ (∑ i, c i) = waringCoefficientBudget k

end OpenConjectures.NumberTheory.OeisA271099
