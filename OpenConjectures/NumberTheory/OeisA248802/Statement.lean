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
OeisA248802: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section

namespace OpenConjectures.NumberTheory.OeisA248802








def a (n : ℕ) : ℕ := (2 ^ (2 ^ n + 2) + 3).minFac


def oeis_248802_conjecture_0 (n : ℕ) : Prop := a (10 * n + 2) = 67

def covered_by_C1 (k : ℕ) : Prop := ∃ m : ℕ, k = 10 * m + 2




def covered_by_C2 (k : ℕ) : Prop := ∃ m : ℕ, k = 36 * m + 16 ∧ m % 5 ≠ 1



def covered_by_C3 (k : ℕ) : Prop := ∃ m : ℕ, k = 84 * m + 22 ∧ m % 5 ≠ 0




def oeis_248802_conjecture_4 (n : ℕ) : Prop := (¬ covered_by_C1 (58 * n + 26) ∧
   ¬ covered_by_C2 (58 * n + 26) ∧
   ¬ covered_by_C3 (58 * n + 26)) →
  a (58 * n + 26) = 1399

set_option linter.unusedVariables false in



def oeis_248802_conjecture_5 (n : ℕ) (h : n % 5 ≠ 2) : Prop := a (138 * n + 6) = 1669

end OpenConjectures.NumberTheory.OeisA248802
