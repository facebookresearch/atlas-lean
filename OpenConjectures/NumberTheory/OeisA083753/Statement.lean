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
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Nat.Digits.Defs

/-!
# OEIS A083753

Source: https://oeis.org/A083753
Attribution: David Consiglio, Jr. and Charles R Greathouse IV (2012); computational context: David
Wasserman. Sequence: Amarnath Murthy and Meenakshi Srikanth.

-/

@[expose] public section
namespace OpenConjectures.NumberTheory.OeisA083753
/-- Decimal digits read identically in both directions; zero uses the empty digit list. -/
def IsDecimalPalindrome (m : ℕ) : Prop :=
  Nat.digits 10 m = (Nat.digits 10 m).reverse
instance (m : ℕ) : Decidable (IsDecimalPalindrome m) :=
  inferInstanceAs (Decidable (Nat.digits 10 m = (Nat.digits 10 m).reverse))

/-- A decimal palindrome exceeding one cannot be an integer power of exponent at least five. -/
def noHighPowerPalindrome : Prop :=
  ∀ (m k : ℕ) (_hm : 1 < m) (_hpal : IsDecimalPalindrome m) (_hk : 5 ≤ k),
    ¬ ∃ x : ℕ, m = x ^ k
end OpenConjectures.NumberTheory.OeisA083753
