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
OeisA306260: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic

@[expose] public section

open Finset Nat

namespace OpenConjectures.NumberTheory.OeisA306260









def A306260 (n : ℕ) : ℕ :=
  let P₁ (w : ℕ) : ℕ := w * (4 * w + 1)
  let P₂ (x : ℕ) : ℕ := x * (4 * x - 1)
  let P₃ (y : ℕ) : ℕ := y * (4 * y - 2)
  let P₄ (z : ℕ) : ℕ := z * (4 * z - 3)

  let B : ℕ := n.succ
  let R := range B
  R.sum fun w =>
    R.sum fun x =>
      R.sum fun y =>
        R.sum fun z =>
          if P₁ w + P₂ x + P₃ y + P₄ z = n then 1 else 0





def oeis_306260_conjecture_1 : Prop := (∀ (n : ℕ), A306260 n > 0) ∧
  (∀ (n : ℕ), A306260 n = 1 ↔ n ∈ ({0, 1, 2, 4, 7, 9, 11, 14, 23, 25, 28, 37} : Finset ℕ))





def oeis_306260_conjecture_3 (n : ℕ) : Prop :=
  ∃ w x y z : ℕ, n = 4 * w^2 + x * (4 * x + 1) + y * (4 * y - 2) + z * (4 * z - 3)

end OpenConjectures.NumberTheory.OeisA306260
