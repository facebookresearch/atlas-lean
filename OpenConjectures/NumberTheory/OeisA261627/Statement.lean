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
Adapted from epoch-research/LeanOpenProblems, google-deepmind/formal-conjectures.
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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
OeisA261627: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA261627









noncomputable def A261627 (n : ℕ) : ℕ :=
  let n' : ℕ := if n % 2 = 1 then 1 else 2

  let candidate_primes : Finset ℕ := Finset.filter Nat.Prime (Finset.range (n + 1))
  Finset.card <| Finset.filter (fun p : ℕ =>
    Nat.Prime p ∧
    let k : ℕ := p * n' - 1
    k < n ∧
    Nat.Prime (n - k) ∧
    Nat.Prime (n + k)
  ) candidate_primes


def A261627_singletons : Finset ℕ :=
  ([5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142] : List ℕ).toFinset





def oeis_261627_conjecture_0 (n : ℕ) : Prop := (n > 6 → A261627 n > 0) ∧
  (A261627 n = 1 ↔ n ∈ A261627_singletons)

def goldbach_conjecture : Prop :=
  ∀ (m : ℕ), 4 ≤ m ∧ Even m →
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ m = p + q



def lemoine_conjecture : Prop :=
  ∀ (n : ℕ), 7 ≤ n ∧ Odd n →
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + 2 * q



def A261627_conjecture : Prop :=
  ∀ (n : ℕ), 6 < n → 0 < A261627 n







def oeis_261627_conjecture_1 : Prop := A261627_conjecture → goldbach_conjecture ∧ lemoine_conjecture

end OpenConjectures.NumberTheory.OeisA261627
