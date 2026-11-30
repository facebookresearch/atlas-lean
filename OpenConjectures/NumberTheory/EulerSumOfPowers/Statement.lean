/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
-/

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
# Euler's sum of powers conjecture
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace OpenConjectures.NumberTheory.EulerSumOfPowers

/-! Source record `FC-EulerSumOfPowers`, ported from FormalConjectures
`Wikipedia/EulerSumOfPowers.lean`. The proved `k = 4` and `k = 5`
counterexamples from the source are retained only as external result metadata.
The retained target concerns `k ≥ 6`; this module does not assert its current status. -/

/-- Euler's sum of powers conjecture for `k ≥ 6`: `n` positive `k`-th powers
summing to a `k`-th power force `n ≥ k`. -/
def eulers_sum_of_powers_conjecture : Prop :=
  ∀ (n k b : ℕ) (_hn : 1 < n) (_hk : 5 < k) (a : Fin n → ℕ)
    (_ha : ∀ i, a i > 0) (_hsum : ∑ i, (a i) ^ k = b ^ k), k ≤ n

end OpenConjectures.NumberTheory.EulerSumOfPowers
