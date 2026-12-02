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
# Odd weird numbers

Source: https://www.erdosproblems.com/470 (archived page edited 18 January 2026).
This proposition denotes the affirmative case of the question whether odd
weird numbers exist, and supplies no answer or affirmative conjectural belief.
Nat.Weird means abundant and not pseudoperfect using proper divisors.
All original mathematical URLs, bibliography and credits: SOURCE-CONTEXT.md.
-/

namespace OpenConjectures.NumberTheory.OddWeirdNumberExistence

/-- Affirmative case of the question whether an odd weird natural number exists. -/
def odd_weird_number_exists : Prop :=
  ∃ n : ℕ, n.Weird ∧ Odd n

end OpenConjectures.NumberTheory.OddWeirdNumberExistence
