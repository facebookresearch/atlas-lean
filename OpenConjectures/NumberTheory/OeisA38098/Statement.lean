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
OeisA38098: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Rat.Defs

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA38098






def a (n : ℕ) : ℕ := (Nat.primesBelow (n ^ 3)).card


def conjecture1 : Prop :=
  ∀ (k : ℕ) (_hk : 2 < k) (n : ℕ) (_hn : 2 ≤ n),
    (Nat.primeCounting ((n + 1) ^ k) : ℚ) / ((n + 1) ^ k : ℚ) <
    (Nat.primeCounting (n ^ k) : ℚ) / (n ^ k : ℚ)


def conjecture2 : Prop :=
  (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
    (Nat.primeCounting (m ^ 2) : ℚ) / (m ^ 2 : ℚ) =
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ) → m = n) ∧
  (∀ n : ℕ, 15646 < n →
    (Nat.primeCounting ((n + 1) ^ 2) : ℚ) / ((n + 1) ^ 2 : ℚ) <
    (Nat.primeCounting (n ^ 2) : ℚ) / (n ^ 2 : ℚ))

end OpenConjectures.NumberTheory.OeisA38098
