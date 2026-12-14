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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Products of composites in triangular blocks

OEIS A093456 uses consecutive closed triangular intervals. The target concerns
only finitely many failures of divisibility by the preceding block product.
The first index is excluded so the predecessor remains a source input.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A093456
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_93456_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/93456_fcb3c502.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/93456_fcb3c502.lean
-/

namespace MathlibExt.NumberTheory.OeisA93456Wanted

/-- Product of composites in the closed triangular block of length n. -/
def triangularCompositeProduct (n : ℕ) : ℕ :=
  ((Finset.Icc (n.choose 2 + 1) ((n + 1).choose 2)).filter
    (fun k => 1 < k ∧ ¬ k.Prime)).prod id

/-- Murthy's conjecture (OEIS A093456, 2004): for all but finitely many n > 1, the product of the
composites from n(n − 1)/2 + 1 to n(n + 1)/2 is divisible by the same product for n − 1. -/
def finite_adjacent_composite_product_nondivisibility : Prop :=
  Set.Finite {n : ℕ | 1 < n ∧ ¬ triangularCompositeProduct (n - 1) ∣
    triangularCompositeProduct n}

/-- Murthy's conjecture (OEIS A093456, 2004): for all but finitely many n > 1, the product of the
composites from n(n − 1)/2 + 1 to n(n + 1)/2 is divisible by the same product for n − 1.

Moved from `OpenConjectures/NumberTheory/OeisA93456`. -/
public theorem_wanted finite_adjacent_composite_product_nondivisibility_holds : finite_adjacent_composite_product_nondivisibility

end MathlibExt.NumberTheory.OeisA93456Wanted
