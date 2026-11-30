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
OeisA69004: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: mixed; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Finset

namespace OpenConjectures.NumberTheory.OeisA69004









def a (n : ℕ) : ℕ :=
  ∑ s ∈ Ico 1 n, if (n ^ 2 + s ^ 2).Prime then 1 else 0


def conjecture1 : Prop :=
  ∀ (n : ℕ) (_hn : 1 < n), 0 < a n



def boundedRatio : Prop :=
  ∃ A B : ℝ, ∀ n : ℕ, 1 < n →
    B < (a n : ℝ) / Nat.primeCounting n ∧
      (a n : ℝ) / Nat.primeCounting n < A


def upperBound : Prop :=
  ∀ n : ℕ, 1 < n → Nat.primeCounting n ≥ a n


@[nolint defsWithUnderscore]
def without_upper_bound : Prop :=
  (∀ n : ℕ, 1 < n → 5 * a n ≥ Nat.primeCounting n) ∧
  Nat.primeCounting 2 = a 2 ∧
  Nat.primeCounting 10 = a 10 ∧
  5 * a 12 = Nat.primeCounting 12


def conjecture2 : Prop :=
  upperBound ∧ without_upper_bound

end OpenConjectures.NumberTheory.OeisA69004
