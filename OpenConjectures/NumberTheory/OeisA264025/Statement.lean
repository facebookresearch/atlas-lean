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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Second hexagonal sums with prime restrictions

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1502.03056
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A264025
* https://oeis.org/A264025/b264025.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A264025_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_264025_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/264025_0f72b283.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/264025_0144cc7d.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/264025_0f72b283.lean
-/

namespace OpenConjectures.NumberTheory.OeisA264025

open Nat Int Finset

/-- The displayed source representation count, using the indicated finite search bounds. -/
noncomputable def squareHexagonalTriangularPrimeRepresentationCount (n : ℕ) : ℕ :=
  Nat.card { p : ℕ × ℕ × ℕ //
    let (x, y, z) := p
    x ^ 2 + y * (2 * y + 1) + z * (z + 1) / 2 = n ∧
    (Nat.Prime z ∨ Nat.Prime (z + 1))
  }

/-- An independent source clause over the displayed integer domain and hypotheses. -/
def primeRestrictedSecondHexagonalUniversality : Prop :=
  ∀ n : ℕ, 0 < n → squareHexagonalTriangularPrimeRepresentationCount n > 0

/-- The source singleton classification with its stated domain and exceptions. -/
def primeRestrictedSecondHexagonalSingletonClassification : Prop :=
  ∀ n : ℕ, squareHexagonalTriangularPrimeRepresentationCount n = 1 ↔ n ∈ ({1, 2, 3, 8, 9, 23, 30,
  44, 48, 198, 219, 1344} : Finset ℕ)

end OpenConjectures.NumberTheory.OeisA264025
