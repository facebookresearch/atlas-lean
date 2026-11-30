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
OeisA261876: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Defs
@[expose] public section

open Nat Finset BigOperators

namespace OpenConjectures.NumberTheory.OeisA261876








def a (n : ℕ) : ℕ :=
  let is_square (k : ℕ) : Prop := IsSquare k


  (Finset.range (n + 1)).sum fun x =>
  (Finset.range (n + 1)).sum fun y =>
  (Finset.range (n + 1)).sum fun z =>
    if _h_z : z > 0 then
      let k := x^2 + y^2 + z^2
      if _h_le : k ≤ n then
        let r := n - k

        if is_square r then
          let condition_expr := (5 * x^2 + 7 * y^2 + 9 * z^2) * y * z

          if is_square condition_expr then 1 else 0
        else 0
      else 0
    else 0


def special_m_set : Set ℕ :=
  {1, 7, 23, 647, 863}





def oeis_261876_conjecture_0 (n : ℕ) : Prop := (n > 0 → a n > 0) ∧
  (a n = 1 ↔ ∃ k m : ℕ, m ∈ special_m_set ∧ n = 4^k * m)

end OpenConjectures.NumberTheory.OeisA261876
