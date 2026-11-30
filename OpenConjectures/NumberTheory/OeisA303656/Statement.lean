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
Copyright 2025 The Formal Conjectures Authors.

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
OeisA303656: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
Historical source status: open; source adequacy: needs_review.
These labels are retained from the source snapshot, not independently reverified.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Log
@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA303656











def num_sum_sq_le (k : ℕ) : ℕ :=
  (Finset.range (Nat.sqrt (k / 2) + 1)).sum fun a =>
    let r := k - a ^ 2
    if r.sqrt * r.sqrt = r then 1 else 0





def A303656 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let C_max := Nat.log 3 n
  let D_max := Nat.log 5 n
  (range (C_max + 1)).sum fun c =>
    (range (D_max + 1)).sum fun d =>
      let sum_powers  := 3 ^ c + 5 ^ d
      if sum_powers ≤ n then
        num_sum_sq_le (n - sum_powers)
      else
        0





def oeis_303656_conjecture_0 : Prop := ∀ n : ℕ, n > 1 → A303656 n > 0






















def IsSumOfTwoSquaresAndPowersOf3And5 (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d

set_option linter.unusedVariables false in




def conjecture (n : ℕ) (hn : 1 < n) : Prop := IsSumOfTwoSquaresAndPowersOf3And5 n

end OpenConjectures.NumberTheory.OeisA303656
