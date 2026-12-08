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
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Four squares with a square bilinear expression

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A271644
* https://oeis.org/A271644/b271644.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A271644_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/271644_01a950f9.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271644_01a950f9.lean
-/

namespace OpenConjectures.NumberTheory.OeisA271644

open Nat Int Finset

/-- Square-root test for a nonnegative integer to be a perfect square. -/
def is_square_check (k : ℕ) : Bool := k.sqrt * k.sqrt = k

/-- The number of (w, x, y, z) ∈ ℕ⁴ with w > 0, w² + x² + y² + z² = n and wx + 2xy + 2yz a
square. -/
noncomputable def bilinearRestrictedFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let B := n.sqrt + 1
  Finset.sum
    ((Finset.range B).filter (fun w => w > 0))
    (fun w =>
      Finset.sum (Finset.range (Nat.sqrt (n - w^2) + 1)) fun x =>
          Finset.sum (Finset.range (Nat.sqrt (n - (w^2 + x^2)) + 1)) fun y =>
              let quad_sum_sq := w^2 + x^2 + y^2
              let z_sq := n - quad_sum_sq
              if is_square_check z_sq then
                let z := z_sq.sqrt
                if is_square_check (w*x + 2*x*y + 2*y*z) then 1 else 0
              else 0
    )

/-- Sun's conjecture (OEIS A271644 (i)): `bilinearRestrictedFourSquareRepresentationCount n` > 0 for
every n > 0. -/
def bilinearSquareFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < n → bilinearRestrictedFourSquareRepresentationCount n > 0

/-- Sun's conjecture (OEIS A271644 (i)), read as an equivalence: for n > 0,
`bilinearRestrictedFourSquareRepresentationCount n` = 1 exactly when n ∈ {3, 7, 15, 47, 71, 379} or
n is a power of 4. -/
def bilinearSquareFourSquareSingletonClassification : Prop :=
  ∀ n : ℕ, 0 < n → (bilinearRestrictedFourSquareRepresentationCount n = 1 ↔ n = 3 ∨ n = 7 ∨ n = 15
  ∨ n = 47 ∨ n = 71 ∨ n = 379 ∨ (∃ k : ℕ, n = 4 ^ k))

end OpenConjectures.NumberTheory.OeisA271644
