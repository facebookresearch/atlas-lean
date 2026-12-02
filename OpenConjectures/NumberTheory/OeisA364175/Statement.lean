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

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Integral factorial-ratio supercongruence

OEIS 364175, archived revision 16. Comment[3] reports an integrality resolution
by David Radcliffe and links a proof. That proof is not independently verified
here. The retained bundle also includes the congruence conjecture in comment[2],
which is not proved in this record; reported integrality alone does not settle
the bundle. The rational formula follows from positive-argument Gamma
recurrence and cancellation of its common factor, as detailed in the source
Gamma recurrence. No fractional argument is rounded; n = 0 gives the empty-product value 1.
Bibliography and original credits accompany the module; no proof is asserted.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA364175

/-- The exact rational product derived from the source fractional-factorial expression. -/
def sixTwoThirdsFactorialRatio (n : ℕ) : ℚ :=
  (((6 * n).factorial : ℚ) * 3 ^ (1 * n)) /
    ((3 * n).factorial * (2 * n).factorial *
      (∏ j ∈ Finset.range (1 * n), (2 * n + 3 + 3 * j)))

/-- Integrality and the source prime-power congruence, retained as one unproved bundle. -/
def six_two_thirds_integral_supercongruence : Prop :=
  ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := sixTwoThirdsFactorialRatio (n * p ^ r)
    let y := sixTwoThirdsFactorialRatio (n * p ^ (r - 1))
    x.den = 1 ∧ y.den = 1 ∧ Int.ModEq (p ^ (3 * r)) x.num y.num

end OpenConjectures.NumberTheory.OeisA364175
