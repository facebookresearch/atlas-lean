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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Four squares with a signed bilinear expression

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A273021
* https://oeis.org/A273021/b273021.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A273021_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/273021_90e4f5d0.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/273021_90e4f5d0.lean
-/

namespace OpenConjectures.NumberTheory.OeisA273021

open Nat Int Finset

/-- The number of (x, y, z, w) ∈ ℕ⁴ with w > 0, x ≤ y, x² + y² + z² + w² = n and 2xy + yz − zw − wx
a square (so nonnegative). -/
def signedBilinearFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let B : ℕ := Nat.sqrt n + 1
  (Finset.range B).sum fun x =>
    (Finset.range B).sum fun y =>
      (Finset.range B).sum fun z =>
        (Finset.range B).sum fun w =>
          if x*x + y*y + z*z + w*w = n ∧ w > 0 ∧ x ≤ y then
            let Q : ℤ := 2 * (x : ℤ) * y + (y : ℤ) * z - (z : ℤ) * w - (w : ℤ) * x
            if Q ≥ 0 then
              let Q_nat := Q.natAbs
              if Q_nat.sqrt * Q_nat.sqrt = Q_nat then 1 else 0
            else
              0
          else
            0

/-- The five bases of the dyadic exceptional families in the source classification. -/
def a273021_M : Finset ℕ := {2, 22, 23, 30, 330}

/-- The twelve additional singleton-count values in the source classification. -/
def a273021_S0 : Finset ℕ := {1, 11, 31, 47, 55, 71, 105, 115, 119, 253, 383, 385}

/-- The union of the source finite and dyadic singleton exceptional families. -/
def a273021_is_one_value (n : ℕ) : Prop :=
  n ∈ a273021_S0 ∨
  ∃ k : ℕ, ∃ m : ℕ, m ∈ a273021_M ∧ n = 4^k * m

/-- Sun's conjecture (OEIS A273021 (i)): `signedBilinearFourSquareRepresentationCount n` > 0 for
every n > 0. -/
def signedBilinearFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < n → signedBilinearFourSquareRepresentationCount n > 0

/-- Sun's conjecture (OEIS A273021 (i)), read as an equivalence: for n > 0,
`signedBilinearFourSquareRepresentationCount n` = 1 exactly when n ∈ `a273021_S0` or n = 4^k·m with
m ∈ `a273021_M`. -/
def signedBilinearFourSquareSingletonClassification : Prop :=
  ∀ n : ℕ, 0 < n → (signedBilinearFourSquareRepresentationCount n = 1 ↔ a273021_is_one_value n)

end OpenConjectures.NumberTheory.OeisA273021
