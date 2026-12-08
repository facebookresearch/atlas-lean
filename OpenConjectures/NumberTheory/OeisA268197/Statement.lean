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
# Four squares with a square linear expression

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* http://listserv.nodak.edu/cgi-bin/wa.exe?A2=NMBRTHRY;852b9c4a.1604
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A268197
* https://oeis.org/A268197/b268197.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_268197_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/268197_8c978291.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/268197_8c978291.lean
-/

namespace OpenConjectures.NumberTheory.OeisA268197

open Nat Int Finset

/-- The number of (w, x, y, z) ∈ ℕ⁴ with w > 0, w² + x² + y² + z² = n and w(25w + 24x + 48y + 96z) a
square. -/
def linearRestrictedFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let is_square_check (m : ℕ) : Prop := (Nat.sqrt m) * (Nat.sqrt m) = m
  let B : ℕ := n + 1
  (Finset.range B).sum fun w =>
  (Finset.range B).sum fun x =>
  (Finset.range B).sum fun y =>
  (Finset.range B).sum fun z =>
    if w > 0 ∧ w^2 + x^2 + y^2 + z^2 = n ∧ is_square_check
      (w * (25 * w + 24 * x + 48 * y + 96 * z)) then 1 else 0

/-- Sun's conjecture (OEIS A268197 (i)): `linearRestrictedFourSquareRepresentationCount n` > 0 for
every n > 0. -/
def linearSquareFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < n → linearRestrictedFourSquareRepresentationCount n > 0

/-- Sun's conjecture (OEIS A268197 (i)), read as an equivalence: for every natural n,
`linearRestrictedFourSquareRepresentationCount n` = 1 exactly when n ∈ {3, 7, 15, 23, 43, 55, 463}
or n = 4^k·m with k ≥ 0 and m ∈ {1, 31, 34}. -/
def linearSquareFourSquareSingletonClassification : Prop :=
  ∀ n : ℕ, linearRestrictedFourSquareRepresentationCount n = 1 ↔ n = 3 ∨ n = 7 ∨ n = 15 ∨ n = 23 ∨
  n = 43 ∨ n = 55 ∨ n = 463 ∨ (∃ k : ℕ, n = 4 ^ k * 1 ∨ n = 4 ^ k * 31 ∨ n = 4 ^ k * 34)

end OpenConjectures.NumberTheory.OeisA268197
