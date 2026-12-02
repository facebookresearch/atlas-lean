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
public import Mathlib.Order.Lattice.Nat

/-!
# OEIS A004290

Source: https://oeis.org/A004290
Attribution: David Radcliffe (2025); sequence: David W. Wilson.

The sequence uses positive indices; index zero is an adapter sentinel.
The bound is restricted to positive n and positive k.

-/

@[expose] public section
namespace OpenConjectures.NumberTheory.OeisA004290
/-- Least positive decimal 0/1 multiple; the empty search at input zero has value zero. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 }
/-- The open question about the maximality bound for decimal 0/1 multiples below a decimal power
minus one. -/
def binaryDigitMultipleBound : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ n : ℕ, 0 < n → n < 10 ^ k - 1 → a n < a (10 ^ k - 1)
end OpenConjectures.NumberTheory.OeisA004290
