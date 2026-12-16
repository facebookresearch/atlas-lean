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
# A diagonal rational-coefficient supercongruence

OEIS A386548, revision15. The finite signed formula is explicitly given in the
archived formula field for the diagonal coefficient construction. The initial
zero-index term uses the usual binomial(-1,0)=1 convention.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A386548
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A386548_supercongruence_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/386548_8788c4f8.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/386548_8788c4f8.lean
-/

namespace MathlibExt.NumberTheory.OeisA386548Wanted

/-- Σ_{k=0}^{⌊n/2⌋} (−1)ᵏ·C(n+k−1,k)·C(n−k−1,n−2k). -/
def diagonalQuadraticRationalCoefficient (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℤ) ^ k *
    ((n + k - 1).choose k : ℤ) * ((n - k - 1).choose (n - 2 * k) : ℤ)

/-- OEIS A386548: for every prime p ≥ 5 and n, k ≥ 1, a(n·pᵏ) ≡ a(n·pᵏ⁻¹) (mod p^(2k)). -/
def diagonal_quadratic_rational_supercongruence : Prop :=
  ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
    Int.ModEq (p ^ (2 * k)) (diagonalQuadraticRationalCoefficient (n * p ^ k))
      (diagonalQuadraticRationalCoefficient (n * p ^ (k - 1)))

/-- OEIS A386548: for every prime p ≥ 5 and n, k ≥ 1, a(n·pᵏ) ≡ a(n·pᵏ⁻¹) (mod p^(2k)).

Moved from `OpenConjectures/NumberTheory/OeisA386548`. -/
public theorem_wanted diagonal_quadratic_rational_supercongruence_holds : diagonal_quadratic_rational_supercongruence

end MathlibExt.NumberTheory.OeisA386548Wanted
