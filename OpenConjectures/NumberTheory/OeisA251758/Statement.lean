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
OeisA251758: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.Divisors
@[expose] public section

open Nat List Finset

namespace OpenConjectures.NumberTheory.OeisA251758









noncomputable def a (n : ℕ) : ℕ :=

  let divisors_list : List ℕ := (Nat.divisors n).sort (· ≤ ·)

  let s_list : List ℕ := (divisors_list.zip divisors_list.tail).map (fun p : ℕ × ℕ => p.fst * p.snd)
  let s : ℕ := s_list.sum

  if s = 0 then 0
  else n ^ 2 / s


def first_occurrence_set (k : ℕ) : Set ℕ :=
  { n : ℕ | n ≥ 2 ∧ a n = k }











def a251758_conjecture_first_occurrences : Prop := (IsLeast (first_occurrence_set 1) 4) ∧
  (IsLeast (first_occurrence_set 2) 2) ∧
  (IsLeast (first_occurrence_set 3) 3) ∧
  (IsLeast (first_occurrence_set 4) 25) ∧
  (IsLeast (first_occurrence_set 5) 5) ∧
  (IsLeast (first_occurrence_set 6) 49) ∧
  (IsLeast (first_occurrence_set 7) 7) ∧
  (IsLeast (first_occurrence_set 9) 2431) ∧
  (IsLeast (first_occurrence_set 10) 121) ∧
  (IsLeast (first_occurrence_set 11) 11) ∧
  (IsLeast (first_occurrence_set 12) 169) ∧
  (IsLeast (first_occurrence_set 13) 13) ∧
  (IsLeast (first_occurrence_set 14) 6678671) ∧
  (IsLeast (first_occurrence_set 15) 7429) ∧
  (IsLeast (first_occurrence_set 16) 289) ∧
  (IsLeast (first_occurrence_set 17) 17)

end OpenConjectures.NumberTheory.OeisA251758
