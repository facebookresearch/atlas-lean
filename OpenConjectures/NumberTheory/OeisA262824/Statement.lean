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
OeisA262824: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA262824









def A262824 (n : Nat) : Nat :=
  (Finset.range (n + 1)).sum fun w =>
  (Finset.range (n + 1)).sum fun x =>
  (Finset.range (n + 1)).sum fun y =>
  (Finset.range (n + 1)).sum fun z =>
    if w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 = n then 1 else 0









def oeis_262824_conjecture_i_and_ii : Prop :=
  (
    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3) ∧
    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3) ∧
    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3) ∧
    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3)
  ) ∧

  (

    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4) ∧

    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4) ∧

    (∀ n : Nat, ∃ w x y z : Nat, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4) ∧

    (∀ n : Nat, ∃ w x y z : Nat, n = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4)
  )

end OpenConjectures.NumberTheory.OeisA262824
