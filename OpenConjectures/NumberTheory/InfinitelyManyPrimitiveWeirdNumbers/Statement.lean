/-
Copyright 2025 The Formal Conjectures Authors.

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
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.NumberTheory.FactorisationProperties

@[expose] public section

/-!
# Primitive weird numbers

Source: https://www.erdosproblems.com/470 (archived page edited 18 January 2026).
Primitive means that no proper divisor is weird. Nat.Weird uses abundance and
failure of pseudoperfection; a perfect number is pseudoperfect, so the strict
abundance convention agrees with the source's non-strict sigma inequality.
The proposition denotes the affirmative case of the infinitude question,
without asserting an answer or attributing an affirmative belief to its authors.
Original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.
-/

namespace OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers

/-- A weird number none of whose proper divisors is weird. -/
def IsPrimitiveWeird (n : ℕ) : Prop :=
  n.Weird ∧ ∀ d ∈ n.properDivisors, ¬ d.Weird

/-- Affirmative case of the question whether there are infinitely many primitive weird numbers. -/
def infinitely_many_primitive_weird_numbers : Prop :=
  Set.Infinite {n : ℕ | IsPrimitiveWeird n}

end OpenConjectures.NumberTheory.InfinitelyManyPrimitiveWeirdNumbers
