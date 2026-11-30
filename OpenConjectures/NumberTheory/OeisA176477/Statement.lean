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
OeisA176477: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA176477








def a : ℕ → ℚ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    let idx : ℚ := n + 2
    let prev := a (n + 1)
    (32 * idx ^ 3 * prev +
      (21 * idx ^ 3 + 22 * idx ^ 2 + 8 * idx + 1) *
        ((2 * (n + 2) - 1).choose (n + 2) : ℚ) ^ 4) /
      (2 * idx + 1) ^ 3


def conjecture1 : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n), (a n).den = 1 ∧ 0 < a n


def conjecture2 : Prop :=
  ∀ (n : ℕ) (_hn : 1 ≤ n),
    ((a n).den = 1 ∧ Odd (a n).num) ↔ ∃ m : ℕ, 1 ≤ m ∧ n = 2 ^ m

end OpenConjectures.NumberTheory.OeisA176477
