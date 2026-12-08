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
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Ternary quadratic sums along six n plus one

Zhi-Wei Sun conjectured (OEIS A290472, 2017) that for every n ≥ 0, 6n + 1 is x² + 3y² + 7z² with x >
0 and y, z ≥ 0, and that this representation is unique only for n = 0, 1, 2, 4, 5, 9, 10, 12, 14,
16, 17, 24, 30, 34, 66, 84, 86, 116, 124, 152, 286.

## Mathematical sources
* https://arxiv.org/abs/1502.03056
* https://arxiv.org/abs/1707.06223
* https://doi.org/10.1007/s11425-015-4994-4
* https://oeis.org/A290472
* https://oeis.org/A290472/b290472.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_290472_conjecture_3.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/290472_5a88c18e.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/290472_5a88c18e.lean
-/

namespace OpenConjectures.NumberTheory.OeisA290472

open Nat Int Finset

/-- The number of triples (x, y, z) of natural numbers with x > 0 and x^2 + 3y^2 + 7z^2 = 6n + 1
(OEIS A290472's a(n)). -/
def positiveTernaryQuadraticRepresentationCount (n : ℕ) : ℕ :=
  let N : ℕ := 6 * n + 1
  let R : ℕ := Nat.sqrt N + 1
  let X := Finset.range R
  let Y := Finset.range R
  let Z := Finset.range R
  let search_space := X.product (Y.product Z)
  Finset.card <| Finset.filter (fun p : ℕ × (ℕ × ℕ) =>
    let x := p.fst
    let y := p.snd.fst
    let z := p.snd.snd
    x > 0 ∧
    x * x + 3 * y * y + 7 * z * z = N
  ) search_space

/-- Zhi-Wei Sun's conjecture (OEIS A290472, 2017), first part: for every n ≥ 0, 6n + 1 is x^2 + 3y^2
+ 7z^2 with x > 0 and y, z ≥ 0. -/
def positiveTernaryQuadraticProgressionUniversality : Prop :=
  ∀ n : ℕ, positiveTernaryQuadraticRepresentationCount n > 0

/-- Zhi-Wei Sun's conjecture (OEIS A290472, 2017), second part: 6n + 1 has exactly one such
representation iff n ∈ {0, 1, 2, 4, 5, 9, 10, 12, 14, 16, 17, 24, 30, 34, 66, 84, 86, 116, 124, 152,
286} (the source says "only for"; the converse is a finite check). -/
def positiveTernaryQuadraticProgressionSingletonClassification : Prop :=
  ∀ n : ℕ, positiveTernaryQuadraticRepresentationCount n = 1 ↔ n ∈ ({0, 1, 2, 4, 5, 9, 10, 12, 14,
  16, 17, 24, 30, 34, 66, 84, 86, 116, 124, 152, 286} : Finset ℕ)

end OpenConjectures.NumberTheory.OeisA290472
