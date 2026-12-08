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

public import OpenConjectures.NumberTheory.AperySums
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

/-!
# Supercongruences for an Apéry power product

OEIS A357960, revision7; the source uses positive n.
The inherited value0 at n=0 is an explicitly excluded extension.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA357960

open OpenConjectures.NumberTheory.AperySums

/-- 0 at n = 0, otherwise aperyZetaThree(n − 1)⁵·aperyZetaTwo(n)⁶. -/
def aperyPowerProduct (n : ℕ) : ℕ :=
  if n = 0 then 0 else aperyZetaThree (n - 1) ^ 5 * aperyZetaTwo n ^ 6

/-- Conjecture 1 of OEIS A357960: for every prime p ≥ 3, a(p) ≡ a(1) (mod p⁵). -/
def apery_power_product_prime_congruence : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    Nat.ModEq (p ^ 5) (aperyPowerProduct p) (aperyPowerProduct 1)

/-- Conjecture 2 of OEIS A357960: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).
-/
def apery_power_product_prime_power_congruence : Prop :=
  ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (aperyPowerProduct (p ^ r))
      (aperyPowerProduct (p ^ (r - 1)))

end OpenConjectures.NumberTheory.OeisA357960
