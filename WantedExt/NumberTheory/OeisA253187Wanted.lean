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
public import Mathlib.Data.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Pentagonal, second pentagonal and generalized decagonal sums

The pentagonal-decagonal positivity component is retained. The broader second-polygonal family
remains held for source-definition confirmation and is not declared here.

Zhi-Wei Sun's conjecture in OEIS A253187 (2015): every natural number is x(3x − 1)/2 + y(3y + 1)/2 +
z(4z − 3) for some natural x, y and integer z. It is stated here, not assumed or proved.

## Mathematical sources
* https://arxiv.org/abs/0905.0635
* https://arxiv.org/abs/1502.03056
* https://oeis.org/A253187
* https://oeis.org/A253187/b253187.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A253187.universal_sum_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_253187_conjecture_1.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/253187_09d5a22f.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/253187_02aef7f1.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/253187_09d5a22f.lean
-/

namespace MathlibExt.NumberTheory.OeisA253187Wanted

open Nat Int Finset

/-- The ordinary pentagonal value at a nonnegative index; the index zero has value zero. -/
def firstPentagonalValue (x : ℕ) : ℕ := (x * (3 * x - 1)) / 2

/-- The pentagonal value at the negative of a nonnegative index. -/
def secondPentagonalValue (y : ℕ) : ℕ := (y * (3 * y + 1)) / 2

/-- One exactly when the nonnegative remainder is a generalized decagonal number. -/
def decagonalDiscriminantIndicator (r : ℕ) : ℕ :=
  if Nat.sqrt (16 * r + 9) * Nat.sqrt (16 * r + 9) = 16 * r + 9 then 1 else 0

/-- The number of pairs (x, y) of natural numbers with x(3x − 1)/2 + y(3y + 1)/2 ≤ n whose remainder
is a generalized decagonal number z(4z − 3), z ∈ ℤ: OEIS A253187's a(n). -/
def pentagonalDecagonalRepresentationCount (n : ℕ) : ℕ :=
  (range (n + 1)).sum fun x =>
    (range (n + 1)).sum fun y =>
      let sum_pent := firstPentagonalValue x + secondPentagonalValue y
      if sum_pent <= n then
        decagonalDiscriminantIndicator (n - sum_pent)
      else
        0

/-- Sun's conjecture (OEIS A253187, 2015): every natural number is x(3x − 1)/2 + y(3y + 1)/2 + z(4z
− 3) for some natural x, y and integer z. -/
def pentagonalDecagonalUniversality : Prop :=
  ∀ (n : ℕ), pentagonalDecagonalRepresentationCount n > 0

/-- Sun's conjecture (OEIS A253187, 2015): every natural number is x(3x − 1)/2 + y(3y + 1)/2 + z(4z
− 3) for some natural x, y and integer z.

Moved from `OpenConjectures/NumberTheory/OeisA253187`. -/
public theorem_wanted pentagonalDecagonalUniversality_holds : pentagonalDecagonalUniversality

end MathlibExt.NumberTheory.OeisA253187Wanted
