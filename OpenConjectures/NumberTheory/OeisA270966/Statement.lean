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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Prime-adjacent squares and pentagonal remainders

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://doi.org/10.1007/s11425-015-4994-4
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A270966
* https://oeis.org/A270966/b270966.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A270966_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_270966_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/270966_bc1b8452.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/270966_4778c44e.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/270966_bc1b8452.lean
-/

namespace OpenConjectures.NumberTheory.OeisA270966

open Nat Int Finset

/-- Whether the nonnegative value has an integral generalized pentagonal index. -/
def is_generalized_pentagonal (k : ℕ) : Prop :=
  (Nat.sqrt (24 * k + 1)) ^ 2 = 24 * k + 1

instance (n : ℕ) : Decidable (is_generalized_pentagonal n) := by
  unfold is_generalized_pentagonal
  infer_instance

/-- The displayed source representation count, using the indicated finite search bounds. -/
def primeAdjacentPentagonalRepresentationCount (n : ℕ) : ℕ :=
  Finset.card <|
  (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))).filter fun xy : ℕ × ℕ =>
    let x := xy.fst
    let y := xy.snd
    let x_sq_y_sq := x * x + y * y
    x_sq_y_sq ≤ n ∧
    x ≤ y ∧
    (Nat.Prime (x + 1) ∨ Nat.Prime (y + 1)) ∧
    is_generalized_pentagonal (n - x_sq_y_sq)

/-- An independent source clause over the displayed integer domain and hypotheses. -/
def primeAdjacentPentagonalUniversality : Prop :=
  ∀ n : ℕ, 0 < n → primeAdjacentPentagonalRepresentationCount n > 0

/-- The source singleton classification with its stated domain and exceptions. -/
def primeAdjacentPentagonalSingletonClassification : Prop :=
  ∀ n : ℕ, primeAdjacentPentagonalRepresentationCount n = 1 ↔ n = 1 ∨ n = 49 ∨ n = 608

end OpenConjectures.NumberTheory.OeisA270966
