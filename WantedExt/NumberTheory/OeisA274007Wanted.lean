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
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Fifth powers and pentagonal sums

Zhi-Wei Sun's Conjecture (i) in OEIS A274007 (2016): every natural number n is x⁵ + 2y⁵ + z(3z −
1)/2 + w(3w + 1)/2 with x, y, z, w natural, and only n = 0, 11, 57, 198, 229, 232, 1168 and 2624
have exactly one such representation. It is stated here, not assumed or proved.

## Mathematical sources
* https://oeis.org/A274007
* https://oeis.org/A274007/b274007.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_274007_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/274007_0c11feb2.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/274007_0c11feb2.lean
-/

namespace MathlibExt.NumberTheory.OeisA274007Wanted

open Nat Int Finset

/-- The number of quadruples (x, y, z, w) of natural numbers with x⁵ + 2y⁵ + z(3z − 1)/2 + w(3w +
1)/2 = n: OEIS A274007's a(n). -/
def fifthPowerPentagonalRepresentationCount (n : ℕ) : ℕ :=
  let P1 (z : ℕ) : ℕ := (z * (3 * z - 1)) / 2
  let P2 (w : ℕ) : ℕ := (w * (3 * w + 1)) / 2
  let B : Finset ℕ := range (n + 1)
  card (
    (B.product B).product (B.product B)
    |>.filter (fun p =>
      let x := p.fst.fst
      let y := p.fst.snd
      let z := p.snd.fst
      let w := p.snd.snd
      x^5 + 2 * y^5 + P1 z + P2 w = n
    )
  )

/-- Sun's conjecture (OEIS A274007, Conjecture (i), 2016): every natural number is x⁵ + 2y⁵ + z(3z −
1)/2 + w(3w + 1)/2 with x, y, z, w natural. -/
def fifthPowerPentagonalUniversality : Prop :=
  ∀ n : ℕ, fifthPowerPentagonalRepresentationCount n > 0

/-- Sun's conjecture (OEIS A274007, Conjecture (i), 2016): every natural number is x⁵ + 2y⁵ + z(3z −
1)/2 + w(3w + 1)/2 with x, y, z, w natural.

Moved from `OpenConjectures/NumberTheory/OeisA274007`. -/
public theorem_wanted fifthPowerPentagonalUniversality_holds : fifthPowerPentagonalUniversality

/-- Sun's conjecture (OEIS A274007, Conjecture (i), 2016): n has exactly one such representation iff
n is 0, 11, 57, 198, 229, 232, 1168 or 2624. -/
def fifthPowerPentagonalSingletonClassification : Prop :=
  ∀ n : ℕ, fifthPowerPentagonalRepresentationCount n = 1 ↔ n ∈ ({0, 11, 57, 198, 229, 232, 1168,
  2624} : Finset ℕ)

/-- Sun's conjecture (OEIS A274007, Conjecture (i), 2016): n has exactly one such representation iff
n is 0, 11, 57, 198, 229, 232, 1168 or 2624.

Moved from `OpenConjectures/NumberTheory/OeisA274007`. -/
public theorem_wanted fifthPowerPentagonalSingletonClassification_holds : fifthPowerPentagonalSingletonClassification

end MathlibExt.NumberTheory.OeisA274007Wanted
