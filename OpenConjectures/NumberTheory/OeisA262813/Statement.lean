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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Cube, square and triangular representations

Zhi-Wei Sun conjectured (OEIS A262813, 2015) that every n > 0 is x³ + y² + z(z+1)/2 with x, y ≥ 0
and z > 0, and that this representation is unique only for n = 1, 9, 21, 35, 98, 152, 306.

## Mathematical sources
* https://doi.org/10.1016/j.jnt.2016.07.024
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A262813
* https://oeis.org/A262813/b262813.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_262813_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/262813_d4378266.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/262813_d4378266.lean
-/

namespace OpenConjectures.NumberTheory.OeisA262813

open Nat Int Finset

/-- The triangular value z(z+1)/2 at a nonnegative index. -/
def triangular (z : ℕ) : ℕ := z * (z + 1) / 2

/-- The number of triples (x, y, z) of natural numbers with z > 0 and x^3 + y^2 + z(z + 1)/2 = n
(OEIS A262813's a(n)). -/
def cubeSquareTriangularRepresentationCount (n : ℕ) : ℕ :=
  (range (n + 1)).sum fun x =>
  (range (n + 1)).sum fun y =>
  (range (n + 1)).sum fun z =>
    if z > 0 ∧ x^3 + y^2 + triangular z = n then 1 else 0

/-- Zhi-Wei Sun's conjecture (OEIS A262813, 2015), first part: every n > 0 is x^3 + y^2 + z(z + 1)/2
with x, y ≥ 0 and z > 0. -/
def cubeSquareTriangularUniversality : Prop :=
  ∀ n : ℕ, 0 < n → cubeSquareTriangularRepresentationCount n > 0

/-- Zhi-Wei Sun's conjecture (OEIS A262813, 2015), second part: for n > 0, n has exactly one such
representation iff n ∈ {1, 9, 21, 35, 98, 152, 306} (the source says "only for"; the converse is a
finite check). -/
def cubeSquareTriangularSingletonClassification : Prop :=
  ∀ n : ℕ, 0 < n → (cubeSquareTriangularRepresentationCount n = 1 ↔ n ∈ ({1, 9, 21, 35, 98, 152,
  306} : Finset ℕ))

end OpenConjectures.NumberTheory.OeisA262813
