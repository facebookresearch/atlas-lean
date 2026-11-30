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
OeisA167918: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA167918






noncomputable def P (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)


noncomputable def S (i : ℕ) : ℕ := P i + P (i + 1)


noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else sInf { k : ℕ | k > n ∧ S n ∣ S k }


def conjecture1 : Prop :=
  ∀ (M : ℕ), ∃ n : ℕ, n ≥ M ∧ n > 0 ∧ S (a n) = 2 * S n


def conjecture_exists_later : Prop :=
  ∀ n > 0, ∃ k > n, S n ∣ S k


def conjecture2 : Prop :=
  ∀ (_ha : ∀ n > 0, a n ≠ 0),
    ∃ C : ℕ, ∀ n : ℕ, n > 0 → S (a n) / S n ≤ C

end OpenConjectures.NumberTheory.OeisA167918
