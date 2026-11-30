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
OeisA268197: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA268197








def A268197 (n : ℕ) : ℕ :=


  let is_square_check (m : ℕ) : Prop := (Nat.sqrt m) * (Nat.sqrt m) = m

  let B : ℕ := n + 1
  (Finset.range B).sum fun w =>
  (Finset.range B).sum fun x =>
  (Finset.range B).sum fun y =>
  (Finset.range B).sum fun z =>
    if w > 0 ∧ w^2 + x^2 + y^2 + z^2 = n ∧ is_square_check
      (w * (25 * w + 24 * x + 48 * y + 96 * z)) then 1 else 0





def oeis_268197_conjecture_i : Prop := (∀ n : ℕ, n > 0 → A268197 n > 0) ∧
  (∀ n : ℕ, A268197 n = 1 ↔
    n = 3 ∨ n = 7 ∨ n = 15 ∨ n = 23 ∨ n = 43 ∨ n = 55 ∨ n = 463 ∨
    (∃ k : ℕ, n = 4^k * 1 ∨ n = 4^k * 31 ∨ n = 4^k * 34))

end OpenConjectures.NumberTheory.OeisA268197
