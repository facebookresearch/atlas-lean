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
OeisA79727: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import OpenConjectures.NumberTheory.OeisA3625.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA79727








def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3


def conjecture1 : Prop :=
  ∀ (p : ℕ) (_hp : OpenConjectures.NumberTheory.OeisA3625.A p),
    a (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3]


def conjecture2 : Prop :=
  ∀ (p : ℕ) (_hp : OpenConjectures.NumberTheory.OeisA3625.A p),
    a (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3]


def conjecture3 : Prop :=
  ∀ (p : ℕ) (_hp : OpenConjectures.NumberTheory.OeisA3625.A p),
    a ((p ^ 2 - 1) / 2) ≡ p ^ 2 [MOD p ^ 4]


def conjecture4 : Prop :=
  ∀ (S : Finset ℕ) (_hS : ∀ p ∈ S, OpenConjectures.NumberTheory.OeisA3625.A p),
    let n := ∏ p ∈ S, p
    n ^ 2 ∣ a ((n - 1) / 2)

end OpenConjectures.NumberTheory.OeisA79727
