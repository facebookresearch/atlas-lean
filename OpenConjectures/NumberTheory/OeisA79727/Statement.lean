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

public import OpenConjectures.NumberTheory.OeisA3625.Statement
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Central binomial-cube supercongruences

OEIS A079727, revision51, records the four selected assertions on primes from
A003625. Only the specified conjectures are targets; related reported results
remain bibliography context. Every target is unproved. The squarefree-product
claim uses a nonempty finite set; its inherited empty-product case is the
separate elementary divisibility1|a(0), not extra conjectural content.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA79727

open OpenConjectures.NumberTheory.OeisA3625

/-- Cumulative central binomial cubes, with the inclusive upper index. -/
def centralBinomialCubeSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k) ^ 3

/-- The proposed congruence at a prime-square input. -/
def central_binomial_cube_prime_square_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p ^ 2)) (8 + p ^ 2)

/-- The proposed congruence at a prime times its predecessor. -/
def central_binomial_cube_prime_predecessor_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p * (p - 1))) (p ^ 2)

/-- The proposed congruence at half the predecessor of a prime square. -/
def central_binomial_cube_half_square_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 4) (centralBinomialCubeSum ((p ^ 2 - 1) / 2)) (p ^ 2)

/-- Divisibility at products of distinct source primes. -/
def central_binomial_cube_squarefree_product_divisibility : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, IsPrimeThreeFiveSixModSeven p) →
    let n := ∏ p ∈ S, p
    n ^ 2 ∣ centralBinomialCubeSum ((n - 1) / 2)

end OpenConjectures.NumberTheory.OeisA79727
