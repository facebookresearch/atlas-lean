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
# Four squares with Pythagorean linear conditions

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A271714
* https://oeis.org/A271714/b271714.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_271714_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/271714_a366ae7d.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271714_a366ae7d.lean
-/

namespace OpenConjectures.NumberTheory.OeisA271714

open Nat Int Finset

/-- The number of (w, x, y, z) ∈ ℕ⁴ with w > 0, w² + x² + y² + z² = n and (10w + 5x)² + (12y + 36z)²
a square. -/
def pythagoreanRestrictedFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let S := range (n.sqrt + 1)
  S.sum fun w =>
  S.sum fun x =>
  S.sum fun y =>
  S.sum fun z =>
    if w > 0 ∧ w^2 + x^2 + y^2 + z^2 = n ∧ IsSquare ((10 * w + 5 * x)^2 + (12 * y + 36 * z)^2)
    then 1
    else 0

/-- Sun's conjecture (OEIS A271714 (i)): `pythagoreanRestrictedFourSquareRepresentationCount n` > 0
for every n > 0. -/
def pythagoreanFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < n → pythagoreanRestrictedFourSquareRepresentationCount n > 0

/-- Sun's conjecture (OEIS A271714 (i)), read as an equivalence: for every natural n,
`pythagoreanRestrictedFourSquareRepresentationCount n` = 1 exactly when n > 0 and n ∈ {7, 9, 19, 49,
133, 589}, n = 2^k, n = 3·2^k, or n = 4^k·q with q ∈ {14, 67, 71, 199}. -/
def pythagoreanFourSquareSingletonClassification : Prop :=
  ∀ n : ℕ, pythagoreanRestrictedFourSquareRepresentationCount n = 1 ↔ 0 < n ∧ (n ∈ ({7, 9, 19, 49,
  133, 589} : Set ℕ) ∨ (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 * 2 ^ k) ∨ (∃ k q : ℕ, q ∈ ({14, 67,
  71, 199} : Set ℕ) ∧ n = 4 ^ k * q))

end OpenConjectures.NumberTheory.OeisA271714
