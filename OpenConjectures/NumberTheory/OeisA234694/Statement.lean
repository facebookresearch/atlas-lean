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
OeisA234694: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Basic
@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA234694










noncomputable def a (n : ℕ) : ℕ :=

  (filter (fun k =>

    let m : ℕ := n - k

    let p_m : ℕ := Nat.nth Nat.Prime (m - 1)
    let p : ℕ := k + p_m

    let p_th_prime : ℕ := Nat.nth Nat.Prime (p - 1)
    Nat.Prime p ∧ Nat.Prime (p_th_prime - p + 1)
  ) (Ico 1 n)).card



noncomputable def p_th_prime (p : ℕ) : ℕ := Nat.nth Nat.Prime (p - 1)





noncomputable def oeis_234694_part_i : Prop :=
  (∀ n : ℕ, 9 < n → 0 < a n) ∧
    ∀ n : ℕ, 51 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
      let p := k + Nat.nth Nat.Prime (n - k - 1)
      Nat.Prime p ∧ Nat.Prime (p_th_prime p + p + 1)





def oeis_234694_conjecture_1 : Prop := oeis_234694_part_i → ∀ N : ℕ, ∃ p : ℕ,
  p > N ∧ Nat.Prime p ∧
    (Nat.Prime (p_th_prime p - p + 1) ∨ Nat.Prime (p_th_prime p + p + 1))

end OpenConjectures.NumberTheory.OeisA234694
