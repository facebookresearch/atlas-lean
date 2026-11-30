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
OeisA299068: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Defs
@[expose] public section

open Nat

namespace OpenConjectures.NumberTheory.OeisA299068









def A299068 (n : ℕ) : ℕ :=
  let m : ℕ := n ^ 2 * (n ^ 2 - 1)
  (m.divisors.filter (fun d => d + n ∈ m.divisors)).card




def A299159 : Set ℕ := {k : ℕ | Nat.Prime (4 * k - 1) ∧ Nat.Prime (6 * k - 1) ∧
  Nat.Prime (12 * k - 1)}






def oeis_299068_conjecture_0 : Prop :=
  ∀ᶠ k in Filter.atTop, k ∈ A299159 → A299068 (12 * k - 2) = 7

end OpenConjectures.NumberTheory.OeisA299068
