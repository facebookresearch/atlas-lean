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
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Alternating triple-binomial supercongruence

OEIS A363983, revision18. The full summation range agrees with the recorded lower
bound because C(2k,n) vanishes below it. Integer signs are retained without clipping.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A363983
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A363983_conjecture_supercongruence.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/363983_3f7e4c53.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/363983_3f7e4c53.lean
* https://mathworld.wolfram.com/StrehlIdentities.html
-/

namespace MathlibExt.NumberTheory.OeisA363983Wanted

/-- Σ_{k=0}^{n} (−1)^(n+k)·C(n,k)·C(n+k−1,k)·C(2k,n). -/
def alternatingTripleBinomialSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) *
    (n.choose k : ℤ) * ((n + k - 1).choose k : ℤ) * ((2 * k).choose n : ℤ)

/-- OEIS A363983: for every prime p ≥ 5 and n, r ≥ 1, a(n·pʳ) ≡ a(n·pʳ⁻¹) (mod p^(3r)). -/
def alternating_triple_binomial_supercongruence : Prop :=
  ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    Int.ModEq (p ^ (3 * r)) (alternatingTripleBinomialSum (n * p ^ r))
      (alternatingTripleBinomialSum (n * p ^ (r - 1)))

/-- OEIS A363983: for every prime p ≥ 5 and n, r ≥ 1, a(n·pʳ) ≡ a(n·pʳ⁻¹) (mod p^(3r)).

Moved from `OpenConjectures/NumberTheory/OeisA363983`. -/
public theorem_wanted alternating_triple_binomial_supercongruence_holds : alternating_triple_binomial_supercongruence

end MathlibExt.NumberTheory.OeisA363983Wanted
