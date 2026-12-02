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
# ternaryQuadraticProgressionUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1502.03056
* https://arxiv.org/abs/1707.06223
* https://arxiv.org/abs/1811.05855
* https://arxiv.org/abs/1906.02538
* https://doi.org/10.1007/s11425-015-4994-4
* https://oeis.org/A286885
* https://oeis.org/A286885/a286885_1.txt
* https://oeis.org/A286885/b286885.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_286885_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/286885_bb7f60c1.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/286885_bb7f60c1.lean
-/

namespace OpenConjectures.NumberTheory.OeisA286885

open Nat Int Finset

/-- The displayed source representation count, using the indicated finite search bounds. -/
def ternaryQuadraticRepresentationCount (n : ℕ) : ℕ :=
  let N : ℕ := 6 * n + 1
  let X_max : ℕ := N.sqrt
  let Y_max : ℕ := (N / 3).sqrt
  let Z_max : ℕ := (N / 54).sqrt
  let X_set : Finset ℕ := Finset.range (X_max + 1)
  let Y_set : Finset ℕ := Finset.range (Y_max + 1)
  let Z_set : Finset ℕ := Finset.range (Z_max + 1)
  let Candidates : Finset (ℕ × ℕ × ℕ) := Finset.product X_set (Finset.product Y_set Z_set)
  Finset.card <| Candidates.filter
    (fun p : ℕ × (ℕ × ℕ) =>
      let x := p.fst
      let y := p.snd.fst
      let z := p.snd.snd
      x^2 + 3 * y^2 + 54 * z^2 = N)

/-- Closed source target over the stated nonnegative integer domain and explicit hypotheses. -/
def ternaryQuadraticProgressionUniversality : Prop :=
  ∀ n : ℕ, ternaryQuadraticRepresentationCount n > 0

end OpenConjectures.NumberTheory.OeisA286885
