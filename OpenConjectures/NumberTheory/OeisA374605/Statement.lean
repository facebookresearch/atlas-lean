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

@[expose] public section

/-!
# Interval divisibility for a weighted Apéry sum

OEIS A374605, revision19. The inclusive integer interval starts at the ceiling
of (2p+1)/3. The integer expression (2p+3)/3 gives exactly that ceiling.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA374605

/-- The four-factor binomial sum from the interval-divisibility question. -/
def weightedAperyBinomialSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k *
    (3 * n + 2 * k).choose n

/-- The proposed divisibility by the prime cube throughout the source interval. -/
def apery_weighted_interval_prime_cube_divisibility : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ,
    (2 * p + 3) / 3 ≤ n → n ≤ p - 1 → p ^ 3 ∣ weightedAperyBinomialSum n

end OpenConjectures.NumberTheory.OeisA374605
