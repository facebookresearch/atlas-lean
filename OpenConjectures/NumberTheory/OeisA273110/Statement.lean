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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Four squares with constrained Pythagorean legs

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A273110
* https://oeis.org/A273110/b273110.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A273110_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/273110_65a036f4.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/273110_65a036f4.lean
-/

namespace OpenConjectures.NumberTheory.OeisA273110

open Nat Int Finset

/-- The number of (x, y, z, w) ∈ ℕ⁴ with y > 0, y ≥ z ≤ w, x² + y² + z² + w² = n and (x + 4y + 4z)²
+ (9x + 3y + 3z)² a square. -/
def pythagoreanLegFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let d : ℕ := n
  Finset.sum (Finset.range (d + 1)) fun x =>
  Finset.sum (Finset.range (d + 1)) fun y =>
  Finset.sum (Finset.range (d + 1)) fun z =>
  Finset.sum (Finset.range (d + 1)) fun w =>
    let E : ℕ := (x + 4 * y + 4 * z)^2 + (9 * x + 3 * y + 3 * z)^2
    if x^2 + y^2 + z^2 + w^2 = n ∧
       y > 0 ∧
       y ≥ z ∧ z ≤ w ∧
       (IsSquare E)
    then 1 else 0

/-- The fourteen bases of the source singleton-count dyadic families. -/
def A273110_set_M : Set ℕ :=
  {1, 7, 23, 31, 39, 47, 55, 71, 79, 119, 151, 191, 311, 671}

/-- Sun's conjecture (OEIS A273110 (i)): `pythagoreanLegFourSquareRepresentationCount n` > 0 for
every n > 0. -/
def pythagoreanLegFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < n → pythagoreanLegFourSquareRepresentationCount n > 0

/-- Sun's conjecture (OEIS A273110 (i)), read as an equivalence: for every natural n,
`pythagoreanLegFourSquareRepresentationCount n` = 1 exactly when n = 4^k·m with m ∈
`A273110_set_M`. -/
def pythagoreanLegFourSquareSingletonClassification : Prop :=
  ∀ n : ℕ, pythagoreanLegFourSquareRepresentationCount n = 1 ↔ ∃ k m : ℕ, m ∈ A273110_set_M ∧ n =
  4 ^ k * m

end OpenConjectures.NumberTheory.OeisA273110
