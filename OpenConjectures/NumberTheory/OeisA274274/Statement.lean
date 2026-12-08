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
# Shifted cube and two-square representations

Zhi-Wei Sun conjectured (OEIS A274274, 2016, from (i)) that for every n ≥ 2, n or n − 2 is x³ + y² +
z² with x, y, z natural, that the same holds with n − 6 for every n ≥ 6, and that every n = 2^k (4m
+ 1) other than 813, 4404, 6420 and 28804 is x³ + y² + z² with x, y, z natural.

## Mathematical sources
* https://oeis.org/A274274
* https://oeis.org/A274274/b274274.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A274274_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/274274_72707c95.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/274274_72707c95.lean
-/

namespace OpenConjectures.NumberTheory.OeisA274274

open Nat Int Finset

/-- The number of triples (x, y, z) of natural numbers with y ≤ z and x^3 + y^2 + z^2 = n (OEIS
A274274's a(n)). -/
def cubeTwoSquareRepresentationCount (n : ℕ) : ℕ :=
  (range (succ n)).sum fun x =>
  (range (succ n)).sum fun y =>
  (range (succ n)).sum fun z =>
    if x ^ 3 + y ^ 2 + z ^ 2 = n ∧ y ≤ z then
      1
    else
      0

/-- n = 2^k (4m + 1) for some natural k and m, that is, n > 0 and the odd part of n is 1 mod 4. -/
def has_form_two_pow_k_times_four_m_plus_one (n : ℕ) : Prop :=
  ∃ (k m : ℕ), n = 2^k * (4 * m + 1)

/-- Zhi-Wei Sun's conjecture (OEIS A274274, 2016, from (i)): for every n ≥ 2, n or n − 2 is x^3 +
y^2 + z^2 with x, y, z natural. -/
def cubeTwoSquareShiftTwoUniversality : Prop :=
  ∀ n : ℕ, 2 ≤ n → cubeTwoSquareRepresentationCount n ≠ 0 ∨ cubeTwoSquareRepresentationCount (n -
  2) ≠ 0

/-- Zhi-Wei Sun's conjecture (OEIS A274274, 2016, from (i)): for every n ≥ 6, n or n − 6 is x^3 +
y^2 + z^2 with x, y, z natural. -/
def cubeTwoSquareShiftSixUniversality : Prop :=
  ∀ n : ℕ, 6 ≤ n → cubeTwoSquareRepresentationCount n ≠ 0 ∨ cubeTwoSquareRepresentationCount (n -
  6) ≠ 0

/-- Zhi-Wei Sun's conjecture (OEIS A274274, 2016, from (i)): every n = 2^k (4m + 1) other than 813,
4404, 6420 and 28804 is x^3 + y^2 + z^2 with x, y, z natural. -/
def cubeTwoSquareExceptionalUniversality : Prop :=
  ∀ n : ℕ, has_form_two_pow_k_times_four_m_plus_one n → (n ≠ 813 ∧ n ≠ 4404 ∧ n ≠ 6420 ∧ n ≠
  28804) → cubeTwoSquareRepresentationCount n ≠ 0

end OpenConjectures.NumberTheory.OeisA274274
