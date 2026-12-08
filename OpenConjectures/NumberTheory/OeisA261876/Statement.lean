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
public import Mathlib.Data.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# weightedFourSquarePositivity

Only the surviving positivity component is stated. The complete uniqueness characterization has a
source-backed recomputed counterexample and is excluded.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* http://listserv.nodak.edu/cgi-bin/wa.exe?A2=NMBRTHRY;852b9c4a.1604
* https://arxiv.org/abs/1604.06723
* https://arxiv.org/abs/2608.11941
* https://oeis.org/A261876
* https://oeis.org/A261876/b261876.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_261876_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/261876_58c573b5.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/261876_58c573b5.lean
-/

namespace OpenConjectures.NumberTheory.OeisA261876

open Nat Int Finset

/-- The number of (x, y, z, w) ∈ ℕ⁴ with z > 0, x² + y² + z² + w² = n and (5x² + 7y² + 9z²)·y·z a
square. -/
def weightedFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let is_square (k : ℕ) : Prop := IsSquare k
  (Finset.range (n + 1)).sum fun x =>
  (Finset.range (n + 1)).sum fun y =>
  (Finset.range (n + 1)).sum fun z =>
    if _h_z : z > 0 then
      let k := x^2 + y^2 + z^2
      if _h_le : k ≤ n then
        let r := n - k
        if is_square r then
          let condition_expr := (5 * x^2 + 7 * y^2 + 9 * z^2) * y * z
          if is_square condition_expr then 1 else 0
        else 0
      else 0
    else 0

/-- Sun's conjecture (OEIS A261876 (i)): `weightedFourSquareRepresentationCount n` > 0 for every n >
0. -/
def weightedFourSquarePositivity : Prop :=
  ∀ n : ℕ, 0 < n → weightedFourSquareRepresentationCount n > 0

end OpenConjectures.NumberTheory.OeisA261876
