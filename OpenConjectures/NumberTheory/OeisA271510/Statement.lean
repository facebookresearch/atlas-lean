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
public import Mathlib.Algebra.Group.Even

@[expose] public section

/-!
# diagonalSquareFourSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A271510
* https://oeis.org/A271510/b271510.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A271510_conjecture_i_positive.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A271510_conjecture_iii.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A271510_conjecture_iv.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/271510_3ed19018.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271510_3ed19018.lean
-/

namespace OpenConjectures.NumberTheory.OeisA271510

open Nat Int Finset

/-- The number of (x, y, z, w) ∈ ℕ⁴ with x ≥ y, x² + y² + z² + w² = n and x² + 8y² + 16z² a
square. -/
def diagonalRestrictedFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let is_square (k : ℕ) : Prop := k.sqrt * k.sqrt = k
  let bound := n.sqrt
  let R : Finset ℕ := Finset.range (bound + 1)
  let search_space : Finset (((ℕ × ℕ) × ℕ) × ℕ) := R.product R |>.product R |>.product R
  Finset.card <| search_space.filter fun p =>
    let x := p.fst.fst.fst
    let y := p.fst.fst.snd
    let z := p.fst.snd
    let w := p.snd
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
    x ≥ y ∧
    is_square (x ^ 2 + 8 * y ^ 2 + 16 * z ^ 2)
/-- Sun's conjecture (OEIS A271510 (i)): `diagonalRestrictedFourSquareRepresentationCount n` > 0 for
every natural n. -/
def diagonalSquareFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < diagonalRestrictedFourSquareRepresentationCount n
/-- Sun's conjecture (OEIS A271510 (iii)): for each of the eight listed pairs (b, c), every natural
n is x² + y² + z² + w² with x, y, z, w ∈ ℕ, x ≥ y and 9x² + by² + cz² a square. -/
def weightedDiagonalFourSquareUniversality : Prop :=
  ∀ (b c : ℕ), (b = 48 ∧ c = 112) ∨
  (b = 63 ∧ c = 7) ∨
  (b = 112 ∧ c = 1008) ∨
  (b = 136 ∧ c = 24) ∨
  (b = 136 ∧ c = 216) ∨
  (b = 360 ∧ c = 40) ∨
  (b = 840 ∧ c = 280) ∨
  (b = 1008 ∧ c = 112) →
  ∀ n : ℕ, ∃ x y z w : ℕ,
    x^2 + y^2 + z^2 + w^2 = n ∧
    x ≥ y ∧
    IsSquare (9*x^2 + b*y^2 + c*z^2)
/-- Sun's conjecture (OEIS A271510 (iv)): the same with 16x² + by² + cz² and the five listed
pairs. -/
def weightedSecondDiagonalFourSquareUniversality : Prop :=
  ∀ (b c : ℕ), (b = 80 ∧ c = 25) ∨
  (b = 81 ∧ c = 48) ∨
  (b = 144 ∧ c = 9) ∨
  (b = 144 ∧ c = 153) ∨
  (b = 177 ∧ c = 48) →
  ∀ n : ℕ, ∃ x y z w : ℕ,
    x^2 + y^2 + z^2 + w^2 = n ∧
    x ≥ y ∧
    IsSquare (16*x^2 + b*y^2 + c*z^2)

end OpenConjectures.NumberTheory.OeisA271510
