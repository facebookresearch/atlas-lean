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
OeisA105210: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/




module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA105210






def sumRelevantPrimeFactors (n : ℕ) : ℕ :=
  (Nat.primeFactors n).sum (fun p => if p < n then p else 0)


def a : ℕ → ℕ
  | 0 => 0
  | 1 => 393
  | n + 2 =>
    let aPrev := a (n + 1)
    aPrev + 1 + sumRelevantPrimeFactors aPrev
termination_by n => n


def nextTermFn (n : ℕ) : ℕ :=
  n + 1 + sumRelevantPrimeFactors n


def sequenceStartingAt (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => k
  | n + 1 => nextTermFn (sequenceStartingAt k n)
termination_by n => n


def sequenceSet (k : ℕ) : Set ℕ :=
  { m | ∃ n : ℕ, 1 ≤ n ∧ sequenceStartingAt k n = m }


def conjecture_disjoint_starting_values : Prop :=
  ∀ j k : ℕ,
    j ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k →
    sequenceSet j ∩ sequenceSet k = ∅


def conjecture : Prop :=
  ∃ K : Set ℕ,
    Set.Infinite K ∧
    (∀ k ∈ K, 1 ≤ k) ∧
    (∀ j k : ℕ,
      j ∈ K → k ∈ K → j ≠ k →
      sequenceSet j ∩ sequenceSet k = ∅)

end OpenConjectures.NumberTheory.OeisA105210
