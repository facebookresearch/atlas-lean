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

public import Mathlib.Data.Nat.Choose.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Three triangular quotients

The positive divisor is fixed before the represented integer. Natural division equals floor
because each numerator is nonnegative and the divisor is positive. The source sequence at divisor
three is supporting context; the target is the full divisor family.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://oeis.org/A256544
* https://oeis.org/A256544/b256544.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_256544_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/256544_c6b60bc6.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/256544_c6b60bc6.lean
-/

namespace MathlibExt.NumberTheory.OeisA256544Wanted

/-- For every positive integer `m`, every natural number is `T x / m + T y / m + T z / m` (floor
division) for some natural numbers `x`, `y`, `z`, where `T x = x * (x + 1) / 2`. -/
def triangularQuotientThreeSumUniversality : Prop :=
  ∀ m : ℕ, 0 < m → ∀ n : ℕ, ∃ x y z : ℕ,
    n = (x + 1).choose 2 / m + (y + 1).choose 2 / m + (z + 1).choose 2 / m

/-- For every positive integer `m`, every natural number is `T x / m + T y / m + T z / m` (floor
division) for some natural numbers `x`, `y`, `z`, where `T x = x * (x + 1) / 2`.

Moved from `OpenConjectures/NumberTheory/OeisA256544`. -/
public theorem_wanted triangularQuotientThreeSumUniversality_holds : triangularQuotientThreeSumUniversality

end MathlibExt.NumberTheory.OeisA256544Wanted
