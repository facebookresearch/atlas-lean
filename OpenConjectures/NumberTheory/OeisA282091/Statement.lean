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
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# orderedCubicLinearFourSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A282091
* https://oeis.org/A282091/b282091.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_282091_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/282091_de4cc382.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/282091_de4cc382.lean
-/

namespace OpenConjectures.NumberTheory.OeisA282091

open Nat Int Finset

/-- Existence of an integer cube root; negative integer cubes are included. -/
def is_perfect_cube (m : ℤ) : Prop := ∃ k : ℤ, m = k ^ 3

noncomputable instance (n : ℤ) : Decidable (is_perfect_cube n) := Classical.dec _

/-- The number of (x, y, z, w) ∈ ℕ⁴ with x ≥ y ≤ z, x ≡ y (mod 2), x² + y² + z² + w² = n and x + y −
z the cube of an integer. -/
noncomputable def orderedCubicLinearFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let B := n.sqrt + 1
  let R := Finset.range B
  let is_square (m : ℕ) : Prop := m.sqrt * m.sqrt = m
  let search_space := R.product R |>.product R
  search_space.filter (fun p : (ℕ × ℕ) × ℕ =>
    let x := p.fst.fst
    let y := p.fst.snd
    let z := p.snd
    let sum_xyz_sq := x^2 + y^2 + z^2
    let w_sq := n - sum_xyz_sq
    sum_xyz_sq ≤ n ∧
    is_square w_sq ∧
    x ≥ y ∧ y ≤ z ∧
    (x % 2 = y % 2) ∧
    is_perfect_cube ((x : ℤ) + (y : ℤ) - (z : ℤ))
  )
  |>.card

/-- Sun's conjecture (OEIS A282091 (i)): `orderedCubicLinearFourSquareRepresentationCount n` > 0 for
every natural n. -/
def parityOrderedCubicLinearFourSquareUniversality : Prop :=
  ∀ n : ℕ, orderedCubicLinearFourSquareRepresentationCount n > 0

/-- Sun's conjecture (OEIS A282091 (i), second part): every natural n is x² + y² + z² + w² with x,
y, z, w ∈ ℕ, x ≤ y ≤ z and x + y − z the cube of an integer. -/
def orderedCubicLinearFourSquareUniversality : Prop :=
  ∀ n : ℕ, ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x ≤ y ∧ y ≤ z ∧ is_perfect_cube ((x
  : ℤ) + (y : ℤ) - (z : ℤ))

end OpenConjectures.NumberTheory.OeisA282091
