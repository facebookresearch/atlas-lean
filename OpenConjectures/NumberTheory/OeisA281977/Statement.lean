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

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# squareCoordinateFourSquareUniversality

The full unbounded source statement is restored from the archived conjecture. The former finite
verification statement remains private provenance and is not an open target.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A281977
* https://oeis.org/A281977/b281977.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A281977_verified_up_to_1e6.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/281977_39e96e66.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/281977_39e96e66.lean
-/

namespace OpenConjectures.NumberTheory.OeisA281977

open Nat Int Finset

/-- The number of (x, y, z, w) ∈ ℕ⁴ with x² + y² + z² + w² = n, x a square and −7x − 8y + 8z + 16w a
square (so nonnegative). -/
def squareCoordinateFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let B : ℕ := n.sqrt
  let R := Finset.range (B + 1)
  R.sum fun x =>
  R.sum fun y =>
  R.sum fun z =>
  R.sum fun w =>
    let sum_sq_eq := x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n
    let x_is_sq := x.sqrt * x.sqrt = x
    let L : ℤ := -7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)
    let L_is_sq := L ≥ 0 ∧ L.sqrt * L.sqrt = L
    if sum_sq_eq ∧ x_is_sq ∧ L_is_sq then 1 else 0

/-- Sun's conjecture (OEIS A281977): `squareCoordinateFourSquareRepresentationCount n` > 0 for every
natural n. -/
def squareCoordinateFourSquareUniversality : Prop :=
  ∀ n : ℕ, squareCoordinateFourSquareRepresentationCount n > 0

end OpenConjectures.NumberTheory.OeisA281977
