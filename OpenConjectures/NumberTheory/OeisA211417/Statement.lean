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
OeisA211417: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: mixed; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA211417











def a (n : ℕ) : ℕ :=
  (Nat.factorial (30 * n) * Nat.factorial n) /
  (Nat.factorial (15 * n) * Nat.factorial (10 * n) * Nat.factorial (6 * n))


def coprimeIndices (r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).filter (fun i => 1 ≤ i ∧ Nat.gcd i 30 = 1)


def divisorProduct (n r : ℕ) : ℤ :=
  (coprimeIndices r).prod (fun i : ℕ => 30 * (n : ℤ) - (i : ℤ))


def thirty_mul_sub_one_dvd_a : Prop :=
  ∀ (n : ℕ), (30 * (n : ℤ) - 1) ∣ (a n : ℤ)


def two_mul_add_one_dvd_seven_mul_a : Prop :=
  ∀ (n : ℕ), (2 * (n : ℤ) + 1) ∣ 7 * (a n : ℤ)


def three_mul_add_one_dvd_a : Prop :=
  ∀ (n : ℕ), (3 * (n : ℤ) + 1) ∣ (a n : ℤ)


def five_mul_add_one_dvd_a : Prop :=
  ∀ (n : ℕ), (5 * (n : ℤ) + 1) ∣ (a n : ℤ)


def product_dvd_forty_two_mul_a : Prop :=
  ∀ (n : ℕ),
    ((2 * (n : ℤ) + 1) * (3 * (n : ℤ) + 1) * (5 * (n : ℤ) + 1)) ∣
      42 * (a n : ℤ)


def general_divisibility : Prop :=
  ∀ (r : ℕ) (_hr : 1 ≤ r),
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, (divisorProduct n r) ∣ (D * (a n : ℤ))


def supercongruence : Prop :=
  ∀ (p k : ℕ) (_hp : p.Prime) (_hp5 : 5 ≤ p) (_hk : 0 < k),
    (p : ℤ) ^ (3 * k) ∣ ((a (p ^ k) : ℤ) - (a (p ^ (k - 1)) : ℤ))

end OpenConjectures.NumberTheory.OeisA211417
