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

public import WantedExt.NumberTheory.OeisA3625Wanted
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Central binomial-cube supercongruences

OEIS A079727, revision51, records the four selected assertions on primes from
A003625. Only the specified conjectures are targets; related reported results
remain bibliography context. Every target is unproved. The squarefree-product
claim uses a nonempty finite set; its inherited empty-product case is the
separate elementary divisibility1|a(0), not extra conjectural content.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A079727
* https://arxiv.org/abs/0911.5665
* https://arxiv.org/abs/1012.3898
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/79727.lean
-/

namespace MathlibExt.NumberTheory.OeisA79727Wanted

open MathlibExt.NumberTheory.OeisA3625Wanted

/-- Σ_{k=0}^{n} C(2k,k)³. -/
def centralBinomialCubeSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k) ^ 3

/-- Bala's conjecture 1 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a(p²) ≡ 8 + p² (mod
p³). -/
def central_binomial_cube_prime_square_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p ^ 2)) (8 + p ^ 2)

/-- Bala's conjecture 1 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a(p²) ≡ 8 + p² (mod
p³).

Moved from `OpenConjectures/NumberTheory/OeisA79727`. -/
public theorem_wanted central_binomial_cube_prime_square_congruence_holds : central_binomial_cube_prime_square_congruence

/-- Bala's conjecture 2 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a(p(p − 1)) ≡ p²
(mod p³). -/
def central_binomial_cube_prime_predecessor_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p * (p - 1))) (p ^ 2)

/-- Bala's conjecture 2 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a(p(p − 1)) ≡ p²
(mod p³).

Moved from `OpenConjectures/NumberTheory/OeisA79727`. -/
public theorem_wanted central_binomial_cube_prime_predecessor_congruence_holds : central_binomial_cube_prime_predecessor_congruence

/-- Bala's conjecture 3 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a((p² − 1)/2) ≡ p²
(mod p⁴). -/
def central_binomial_cube_half_square_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 4) (centralBinomialCubeSum ((p ^ 2 - 1) / 2)) (p ^ 2)

/-- Bala's conjecture 3 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a((p² − 1)/2) ≡ p²
(mod p⁴).

Moved from `OpenConjectures/NumberTheory/OeisA79727`. -/
public theorem_wanted central_binomial_cube_half_square_congruence_holds : central_binomial_cube_half_square_congruence

/-- Bala's conjecture 4 in OEIS A079727: if n is the product of a nonempty finite set of primes ≡ 3,
5 or 6 (mod 7), then n² divides a((n − 1)/2). -/
def central_binomial_cube_squarefree_product_divisibility : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ p ∈ S, IsPrimeThreeFiveSixModSeven p) →
    let n := ∏ p ∈ S, p
    n ^ 2 ∣ centralBinomialCubeSum ((n - 1) / 2)

/-- Bala's conjecture 4 in OEIS A079727: if n is the product of a nonempty finite set of primes ≡ 3,
5 or 6 (mod 7), then n² divides a((n − 1)/2).

Moved from `OpenConjectures/NumberTheory/OeisA79727`. -/
public theorem_wanted central_binomial_cube_squarefree_product_divisibility_holds : central_binomial_cube_squarefree_product_divisibility

end MathlibExt.NumberTheory.OeisA79727Wanted
