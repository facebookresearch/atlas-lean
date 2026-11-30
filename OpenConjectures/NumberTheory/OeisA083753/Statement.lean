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
OeisA083753: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: unknown; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA083753







def IsDecimalPalindrome (m : ℕ) : Prop :=
  Nat.digits 10 m = (Nat.digits 10 m).reverse


instance (m : ℕ) : Decidable (IsDecimalPalindrome m) :=
  inferInstanceAs (Decidable (Nat.digits 10 m = (Nat.digits 10 m).reverse))

open Classical in

noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ m, 0 < m ∧ IsDecimalPalindrome m ∧ (Nat.divisors m).card = n then
    Nat.find h
  else
    0


def conjecture : Prop :=
  ∀ (m k : ℕ) (_hm : 1 < m) (_hpal : IsDecimalPalindrome m) (_hk : 5 ≤ k),
    ¬ ∃ x : ℕ, m = x ^ k

end OpenConjectures.NumberTheory.OeisA083753
