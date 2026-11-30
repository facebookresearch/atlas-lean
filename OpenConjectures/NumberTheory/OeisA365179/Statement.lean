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
OeisA365179: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

open Nat
universe u

namespace OpenConjectures.NumberTheory.OeisA365179









noncomputable def A365179 (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 2
  | k + 2 =>
    let p : ℕ := Nat.nth Nat.Prime (k.succ)
    if p % 3 = 2 then
      p ^ 6
    else
      p ^ 7


noncomputable def prime_of_index (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)




def is_possible_aut_order_power (p m : ℕ) : Prop :=
  (∃ (k : ℕ) (_hk : 0 < k), m = p ^ k) ∧
  (∃ (G : Type) (_inst_group : Group G) (_inst_fintype : Fintype G)
    (_inst_aut_fintype : Fintype (MulAut G)),
    1 < Fintype.card G ∧ Fintype.card (MulAut G) = m)

set_option linter.unusedVariables false in




def A365179_conjecture_1 (n : ℕ) (hn : 2 ≤ n) : Prop := let p := prime_of_index n;
  is_possible_aut_order_power p (A365179 n) ∧
  ∀ m' : ℕ, (is_possible_aut_order_power p m') → (A365179 n) ≤ m'

open Nat Group Fintype MulAut

set_option linter.unusedVariables false in






def oeis_365179_conjecture_2 : Prop := ∀ (n : ℕ) (hn : 2 ≤ n),
    ∀ (G : Type u) [Group G] [Fintype G] [Fintype (MulAut G)],
      (Fintype.card (MulAut G) = A365179 n) →

      (Fintype.card G = A365179 n / Nat.nth Nat.Prime (n - 1)) ∧

      (Nat.nth Nat.Prime (n - 1) % 3 = 2 →
       ∀ (H : Type u) [Group H] [Fintype H] [Fintype (MulAut H)],
          Fintype.card (MulAut H) = A365179 n →
          Nonempty (G ≃* H))

end OpenConjectures.NumberTheory.OeisA365179
