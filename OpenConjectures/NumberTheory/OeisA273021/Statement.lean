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
OeisA273021: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Nat Int Finset

namespace OpenConjectures.NumberTheory.OeisA273021








def A273021 (n : ℕ) : ℕ :=
  let B : ℕ := Nat.sqrt n + 1
  (Finset.range B).sum fun x =>
    (Finset.range B).sum fun y =>
      (Finset.range B).sum fun z =>
        (Finset.range B).sum fun w =>

          if x*x + y*y + z*z + w*w = n ∧ w > 0 ∧ x ≤ y then

            let Q : ℤ := 2 * (x : ℤ) * y + (y : ℤ) * z - (z : ℤ) * w - (w : ℤ) * x

            if Q ≥ 0 then
              let Q_nat := Q.natAbs

              if Q_nat.sqrt * Q_nat.sqrt = Q_nat then 1 else 0
            else
              0
          else
            0



def a273021_M : Finset ℕ := {2, 22, 23, 30, 330}

def a273021_S0 : Finset ℕ := {1, 11, 31, 47, 55, 71, 105, 115, 119, 253, 383, 385}


def a273021_is_one_value (n : ℕ) : Prop :=
  n ∈ a273021_S0 ∨

  ∃ k : ℕ, ∃ m : ℕ, m ∈ a273021_M ∧ n = 4^k * m

set_option linter.unusedVariables false in




def A273021_conjecture_i (n : ℕ) (hn : n > 0) : Prop :=
  A273021 n > 0 ∧ (A273021 n = 1 ↔ a273021_is_one_value n)

end OpenConjectures.NumberTheory.OeisA273021
