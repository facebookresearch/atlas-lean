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
OeisA160324: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import MathlibExt.NumberTheory.PolygonalNumber

@[expose] public section

open Filter

namespace OpenConjectures.NumberTheory.OeisA160324







def pentagonal (y : ℕ) : ℕ := Nat.polygonalNumber 5 y


def hexagonal (z : ℕ) : ℕ := Nat.polygonalNumber 6 z


def a (n : ℕ) : ℕ :=
  let max_coord_bound := n.sqrt + 2
  ∑ x ∈ Finset.range max_coord_bound,
    ∑ y ∈ Finset.range max_coord_bound,
      ∑ z ∈ Finset.range max_coord_bound,
        if x ^ 2 + pentagonal y + hexagonal z = n then 1 else 0


def conjecture1 : Prop :=
  ∀ (n : ℕ), 0 < a n


def conjecture2 : Prop :=
  ∀ (m : ℕ) (_hm : m > 2) (n : ℕ),
    ∃ x : Fin m → ℕ, n = ∑ i : Fin m, Nat.polygonalNumber (m + (i : ℕ) + 1) (x i)


def conjecture3 : Prop :=
  ∀ (k : ℕ) (_hk : 0 < k), ∃ n : ℕ, a n = k


def conjecture4 : Prop :=
  ∀ (m : ℕ) (_hm : 2 < m) (n : ℕ),
    ∃ x1 x2 x3 r : ℕ, r ≤ m - 3 ∧
      n = Nat.polygonalNumber (m + 1) x1 + Nat.polygonalNumber (m + 2) x2 +
        Nat.polygonalNumber (m + 3) x3 + r


def conjecture5 : Prop :=
  ∀ (m : ℕ) (_hm : 2 < m),
    ∀ᶠ n in Filter.atTop,
      ∃ x1 x2 x3 : ℕ,
        n = Nat.polygonalNumber (m + 1) x1 + Nat.polygonalNumber (m + 2) x2 +
          Nat.polygonalNumber (m + 3) x3

end OpenConjectures.NumberTheory.OeisA160324
