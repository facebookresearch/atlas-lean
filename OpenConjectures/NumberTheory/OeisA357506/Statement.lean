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
# Supercongruence for an Apéry cube product

OEIS A357506, revision12; Peter Bala, October2022.
The source sequence has offset1. The totalized value at0 is not a source claim.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA357506

open OpenConjectures.NumberTheory.AperySums

/-- The Apéry cube product; source inputs start at one. -/
def aperyCubeProduct (n : ℕ) : ℕ := aperyZetaTwo n ^ 3 * aperyZetaTwo (n - 1)

/-- The proposed prime-modulus supercongruence for the Apéry cube product. -/
def apery_cube_product_prime_congruence : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → Nat.ModEq (p ^ 5) (aperyCubeProduct p) 27

end OpenConjectures.NumberTheory.OeisA357506
