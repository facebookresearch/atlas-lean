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
OeisA256544: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA256544





def triangular (x : ℕ) : ℕ := x * (x + 1) / 2






def A256544_elements (n : ℕ) : Finset ℕ :=

  let max_range : ℕ := 4 * n + 2

  (range max_range).image (fun x : ℕ => (triangular x.succ) / 3)
    |> Finset.filter (fun v => v ≤ n)







def A256544 (n : ℕ) : ℕ :=
  let Vs := A256544_elements n

  Vs.sum fun a =>
    Vs.sum fun b =>

      (Vs.filter fun c =>
        a ≤ b ∧ b ≤ c ∧ a + b + c = n
      ).card

set_option linter.unusedVariables false in




def oeis_256544_conjecture_0 (m : ℕ) (hm : m > 0) (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = triangular x / m + triangular y / m + triangular z / m

end OpenConjectures.NumberTheory.OeisA256544
