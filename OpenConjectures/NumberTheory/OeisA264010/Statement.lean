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

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Prime-restricted polygonal sums

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A264010
* https://oeis.org/A264010/b264010.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_264010_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/264010_036e920e.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/264010_036e920e.lean
-/

namespace OpenConjectures.NumberTheory.OeisA264010

open Nat Int Finset

/-- The displayed source representation count, using the indicated finite search bounds. -/
def squarePronicTriangularPrimeRepresentationCount (n : ℕ) : ℕ :=
  let T (z : ℕ) : ℕ := z * (z + 1) / 2
  let prime_cond (k : ℕ) : Prop := k.Prime ∨ (k + 1).Prime
  let B := 2 * n + 2
  (range B).sum fun x =>
    (range B).sum fun y =>
      (range B).sum fun z =>
        if _h : x * x + y * (y + 1) + T z = n ∧ prime_cond y ∧ prime_cond z then 1 else 0

/-- An independent source clause over the displayed integer domain and hypotheses. -/
def primeRestrictedPolygonalUniversality : Prop :=
  ∀ n : ℕ, 2 < n → squarePronicTriangularPrimeRepresentationCount n > 0

/-- The source singleton classification with its stated domain and exceptions. -/
def primeRestrictedPolygonalSingletonClassification : Prop :=
  ∀ n : ℕ, 2 < n → (squarePronicTriangularPrimeRepresentationCount n = 1 ↔ n ∈ ({3, 4, 5, 6, 10,
  11, 15, 20, 29, 1125} : Finset ℕ))

end OpenConjectures.NumberTheory.OeisA264010
