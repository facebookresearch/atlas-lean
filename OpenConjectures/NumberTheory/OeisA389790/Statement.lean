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
OeisA389790: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice.Nat

@[expose] public section


open Nat

namespace OpenConjectures.NumberTheory.OeisA389790






noncomputable def next_prime (r : ℕ) : ℕ :=


  sInf {k : ℕ | Nat.Prime k ∧ r < k}


noncomputable def S_sum (r : ℕ) : ℕ := r + next_prime r





noncomputable def a (n : ℕ) : ℕ :=
  let target := 2 * n
  let R := Finset.range target

  Finset.card <| Finset.filter (fun pr : ℕ × ℕ =>
    let (p, q) := pr
    Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ S_sum p + S_sum q = target
  ) (R ×ˢ R)


def is_conjectured_largest_value (n_max k : ℕ) : Prop :=
  a n_max = k ∧ ∀ n > n_max, a n ≠ k
















def oeis_A389790_conjecture_max_n : Prop := is_conjectured_largest_value 833 2 ∧
  is_conjectured_largest_value 1487 3 ∧
  is_conjectured_largest_value 1411 4 ∧
  is_conjectured_largest_value 1523 5 ∧
  is_conjectured_largest_value 1747 6 ∧
  is_conjectured_largest_value 2621 7 ∧
  is_conjectured_largest_value 2153 8 ∧
  is_conjectured_largest_value 3091 9 ∧
  is_conjectured_largest_value 3238 10

def oeis_a389790_conjecture_1 : Prop := ∀ n : ℕ, 474 ≤ n → 0 < a n

end OpenConjectures.NumberTheory.OeisA389790
