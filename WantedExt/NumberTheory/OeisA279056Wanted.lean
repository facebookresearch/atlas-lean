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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# asymmetricCubicFourSquarePositivity

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A279056
* https://oeis.org/A279056/b279056.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A279056_conjecture_ii.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/279056_4b0c7b8a.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/279056_4b0c7b8a.lean
-/

namespace MathlibExt.NumberTheory.OeisA279056Wanted

open Nat Int Finset

/-- For `n > 0`, the number of `(w, x, y, z)` in ℕ⁴ with `0 < w`,
`w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = n` and `x ^ 3 + 8 * y * z * (2 * y - z)` a square in ℤ, and `0` at
`n = 0`. This is the count of part (ii) of the conjecture in OEIS A279056, not the sequence itself,
whose condition is `x ^ 3 + 4 * y * z * (y - z)`. -/
def asymmetricCubicFourSquareRepresentationCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let B : ℕ := n.sqrt + 1
  let R : Finset ℕ := range B
  let S := ((R.product R).product R).product R
  Finset.card <| S.filter fun p =>
    let w := p.fst.fst.fst
    let x := p.fst.fst.snd
    let y := p.fst.snd
    let z := p.snd
    let square_cond : Prop :=
      let val : ℤ := (x : ℤ)^3 + 8 * (y : ℤ) * (z : ℤ) * (2 * (y : ℤ) - (z : ℤ))
      IsSquare val
    w > 0 ∧
    w^2 + x^2 + y^2 + z^2 = n ∧
    square_cond

/-- Part (ii) of Sun's conjecture in OEIS A279056:
`asymmetricCubicFourSquareRepresentationCount n > 0` for every `n > 0`. -/
def asymmetricCubicFourSquarePositivity : Prop :=
  ∀ (n : ℕ), n > 0 → 0 < asymmetricCubicFourSquareRepresentationCount n

/-- Part (ii) of Sun's conjecture in OEIS A279056:
`asymmetricCubicFourSquareRepresentationCount n > 0` for every `n > 0`.

Moved from `OpenConjectures/NumberTheory/OeisA279056`. -/
public theorem_wanted asymmetricCubicFourSquarePositivity_holds : asymmetricCubicFourSquarePositivity

end MathlibExt.NumberTheory.OeisA279056Wanted
