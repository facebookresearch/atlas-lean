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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Alternating binomial-square supercongruence

OEIS A361711, revision20. The signed provider preserves the source's n=1 value.
The value0 at n=0 is an extension outside the source offset1.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA361711

/-- The source alternating binomial-square sum, with its exceptional first input. -/
def alternatingBinomialSquareSum : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * ((n + 2).choose k : ℤ) ^ 2 * (n.choose k : ℤ)

/-- The proposed congruence between consecutive prime-power scales. -/
def alternating_binomial_square_prime_power_congruence : Prop :=
  ∀ p k : ℕ, p.Prime → 5 ≤ p → 1 ≤ k →
    Int.ModEq (p ^ (3 * k)) (alternatingBinomialSquareSum (p ^ k))
      (alternatingBinomialSquareSum (p ^ (k - 1)))

end OpenConjectures.NumberTheory.OeisA361711
