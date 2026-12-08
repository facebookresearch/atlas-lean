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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Products of reciprocal prime sums

Barbeau's question [Ba76], also in [ErGr80]: https://www.erdosproblems.com/307.
Are there two finite sets of primes whose reciprocal sums multiply to one?
The proposition denotes the affirmative case and supplies no answer. Finite
sets exclude repetitions; nonemptiness and disjointness need no extra premise.
The source's examples with 1 belong to a weakened coprime question, not this one.
Original mathematical source URLs, bibliography and credits: SOURCE-CONTEXT.md.
-/

namespace OpenConjectures.NumberTheory.ErdosProblem307

/-- Affirmative case of the question whether two finite reciprocal prime sums multiply to one. -/
def reciprocal_prime_sum_product_one_exists : Prop :=
  ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1

end OpenConjectures.NumberTheory.ErdosProblem307
