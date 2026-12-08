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

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-!
# Divisor-sum remainder five

OEIS A076495 records the least positive witness of each remainder, using zero
when no witness exists. The source marks the zero entry for remainderfive as
conjectural. The target directly states the equivalent nonexistence claim.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA76495

/-- The conjecture of OEIS A076495 that no positive integer n has σ(n) mod n = 5, σ the sum of
divisors. -/
def divisor_sum_remainder_five_impossible : Prop :=
  ∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n % n ≠ 5

end OpenConjectures.NumberTheory.OeisA76495
