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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Parity balance of powers of three halves

OEIS A071532 asks an eventual square-root question and proposes log-square
order with an estimated coefficient1.4..... . Only the positive-coefficient
order assertion has a precise numerical-free formal meaning; no exact constant
or accuracy is guessed. The earlier universal positivity assertion is reported
refuted by a large finite computation, which is not imported as a proof here.
The two target Props are not jointly assumed true; their affirmative forms
are incompatible by the relative growth rates of log-square and square-root.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA71532

/-- Odd-minus-even parity balance of the floors of positive powers of three halves. -/
def threeHalvesPowerParityBalance (n : ℕ) : ℤ :=
  - ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (3 ^ k / 2 ^ k)

/-- Affirmative case of the source eventual square-root question, with no answer asserted. -/
def three_halves_parity_balance_exceeds_square_root : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (threeHalvesPowerParityBalance n : ℝ) > Real.sqrt n

/-- Positive-coefficient log-square order proposed by the source; numeric estimate is context. -/
def three_halves_parity_balance_log_square_order : Prop :=
  ∃ C : ℝ, 0 < C ∧ Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (threeHalvesPowerParityBalance n : ℝ))
    (fun n : ℕ => C * Real.log n ^ 2)

end OpenConjectures.NumberTheory.OeisA71532
