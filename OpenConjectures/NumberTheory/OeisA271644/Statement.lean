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
OeisA271644: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Nat BigOperators

namespace OpenConjectures.NumberTheory.OeisA271644






def is_square_check (k : ℕ) : Bool := k.sqrt * k.sqrt = k






noncomputable def A271644 (n : ℕ) : ℕ :=


  let B := n.sqrt + 1

  Finset.sum
    ((Finset.range B).filter (fun w => w > 0))
    (fun w =>

      Finset.sum (Finset.range (Nat.sqrt (n - w^2) + 1)) fun x =>

          Finset.sum (Finset.range (Nat.sqrt (n - (w^2 + x^2)) + 1)) fun y =>
              let quad_sum_sq := w^2 + x^2 + y^2

              let z_sq := n - quad_sum_sq
              if is_square_check z_sq then
                let z := z_sq.sqrt

                if is_square_check (w*x + 2*x*y + 2*y*z) then 1 else 0
              else 0
    )





def oeis_A271644_conjecture_i : Prop := (∀ (n : ℕ), n > 0 → A271644 n > 0) ∧
  (∀ (n : ℕ), n > 0 →
    (A271644 n = 1 ↔
      n = 3 ∨ n = 7 ∨ n = 15 ∨ n = 47 ∨ n = 71 ∨ n = 379 ∨ (∃ (k : ℕ), n = 4^k)))

end OpenConjectures.NumberTheory.OeisA271644
