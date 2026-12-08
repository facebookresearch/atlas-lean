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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# signedLinearFourSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A281939
* https://oeis.org/A281939/b281939.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_281939_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/281939_3887a373.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/281939_3887a373.lean
-/

namespace OpenConjectures.NumberTheory.OeisA281939

open Nat Int Finset

/-- The number of (x, y, z) ∈ ℕ³ and w ∈ ℤ with x² + y² + z² + w² = n and both x − y and 3z + w
squares (so nonnegative). -/
noncomputable def signedLinearFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let B : ℕ := n.sqrt
  let n_int : ℤ := n
  let S_nat : Finset ℕ := Finset.range (B + 1)
  let S_int : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let Candidates : Finset (((ℕ × ℕ) × ℕ) × ℤ) :=
    (S_nat.product S_nat).product S_nat |>.product S_int
  (Candidates.filter fun p =>
    let x := p.fst.fst.fst;
    let y := p.fst.fst.snd;
    let z := p.fst.snd;
    let w := p.snd;
    let x_z : ℤ := x;
    let y_z : ℤ := y;
    let z_z : ℤ := z;
    let is_perfect_square (k : ℤ) : Prop := k ≥ 0 ∧ Int.sqrt k * Int.sqrt k = k;
    x_z^2 + y_z^2 + z_z^2 + w^2 = n_int ∧
    is_perfect_square (x_z - y_z) ∧
    is_perfect_square (3 * z_z + w)
  ).card

/-- Sun's conjecture (OEIS A281939 (i)): `signedLinearFourSquareRepresentationCount n` > 0 for every
natural n. -/
def signedLinearFourSquareUniversality : Prop :=
  ∀ n : ℕ, signedLinearFourSquareRepresentationCount n > 0

end OpenConjectures.NumberTheory.OeisA281939
