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
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Eventual periodicity of an exponential-binomial recurrence

OEIS A370092 gives the rational recurrence and conjectures eventual periods
dividing the totient. Its half-coefficients are integers for positive summation
indices; the integer recurrence here is derived from their even/odd formulas.
It preserves the source values without extracting numerators from unproved
rational integrality. No periodicity proof or answer is asserted.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.
-/

namespace OpenConjectures.NumberTheory.OeisA370092

/-- The integer half-coefficient of the source recurrence, on positive indices. -/
def exponentialRecurrenceCoefficient (j : ℕ) : ℤ :=
  if j = 0 then 0 else if j % 2 = 0 then -(2 : ℤ) ^ (j - 1)
  else 1 + (2 : ℤ) ^ (j - 1)

/-- The source recurrence in its integer form. -/
def signedExponentialBinomialRecurrence (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | m + 1 => (-1 : ℤ) ^ (m + 1) +
      ∑ k ∈ Finset.range (m + 1), ((m + 1).choose (k + 1) : ℤ) *
        exponentialRecurrenceCoefficient (k + 1) * signedExponentialBinomialRecurrence (m - k)
termination_by n

/-- The proposed positive eventual period dividing the totient of each modulus. -/
def signed_exponential_recurrence_eventual_periodicity : Prop :=
  ∀ k : ℕ, 2 < k → ∃ P : ℕ, 0 < P ∧ P ∣ k.totient ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Int.ModEq k (signedExponentialBinomialRecurrence (n + P))
        (signedExponentialBinomialRecurrence n)

end OpenConjectures.NumberTheory.OeisA370092
