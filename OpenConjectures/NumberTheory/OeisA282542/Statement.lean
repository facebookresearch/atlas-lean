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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# squareCoordinateLinearFourSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A282542
* https://oeis.org/A282542/b282542.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_282542_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/282542_5e475a24.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/282542_5e475a24.lean
-/

namespace OpenConjectures.NumberTheory.OeisA282542

open Nat Int Finset

/-- The number of (x, y, z, w) ∈ ℕ⁴ with x² + y² + z² + w² = n, x + 3y + 5z a square and at least
one of y, z, w a square. -/
def squareCoordinateLinearFourSquareRepresentationCount (n : ℕ) : ℕ :=
  (range (Nat.sqrt n + 1)).sum fun x =>
    (range (Nat.sqrt n + 1)).sum fun y =>
      (range (Nat.sqrt n + 1)).sum fun z =>
        (range (Nat.sqrt n + 1)).sum fun w =>
          if x^2 + y^2 + z^2 + w^2 = n ∧
             IsSquare (x + 3 * y + 5 * z) ∧
             (IsSquare y ∨ IsSquare z ∨ IsSquare w)
          then 1 else 0

/-- Sun's conjecture (OEIS A282542): `squareCoordinateLinearFourSquareRepresentationCount n` > 0 for
every natural n. -/
def squareCoordinateLinearFourSquareUniversality : Prop :=
  ∀ (n : ℕ), squareCoordinateLinearFourSquareRepresentationCount n > 0

end OpenConjectures.NumberTheory.OeisA282542
