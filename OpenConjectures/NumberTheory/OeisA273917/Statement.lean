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
# squareQuarticQuinticPositivity

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* http://maths.nju.edu.cn/~zwsun/179b.pdf
* https://arxiv.org/abs/1604.06723
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A273917
* https://oeis.org/A273917/b273917.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a273917_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/273917_3cc18366.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/273917_3cc18366.lean
-/

namespace OpenConjectures.NumberTheory.OeisA273917

open Nat Int Finset

/-- The displayed source representation count, using the indicated finite search bounds. -/
def squareQuarticQuinticRepresentationCount (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum fun w =>
  (Finset.range (n + 1)).sum fun x =>
  (Finset.range (n + 1)).sum fun y =>
  (Finset.range (n + 1)).sum fun z =>
    if w > 0 ∧ w^2 + 3 * x^2 + y^4 + z^5 = n then 1 else 0

/-- Closed source target over the stated nonnegative integer domain and explicit hypotheses. -/
def squareQuarticQuinticPositivity : Prop :=
  ∀ (n : ℕ), n > 0 → squareQuarticQuinticRepresentationCount n > 0

end OpenConjectures.NumberTheory.OeisA273917
