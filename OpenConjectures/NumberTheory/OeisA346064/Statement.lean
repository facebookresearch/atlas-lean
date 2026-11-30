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
OeisA346064: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section

open Nat Finset List

namespace OpenConjectures.NumberTheory.OeisA346064







noncomputable def A346064 (n : ℕ) : ℕ :=
  if n < 10 then 0 else
  let D := Nat.digits 10 n
  let L := D.length

  let indices := Finset.range L

  let all_digits := Finset.range 10

  let index_pairs : Finset (ℕ × ℕ) :=
    (indices.product indices).filter (fun p => p.fst < p.snd)

  let transformed_numbers : Finset ℕ := index_pairs.biUnion fun ⟨i, j⟩ =>

    let d_i_orig := D[i]!
    let d_j_orig := D[j]!

    let allowed_replacements_r := all_digits.filter (fun r => r ≠ d_i_orig)
    let allowed_replacements_s := all_digits.filter (fun s => s ≠ d_j_orig)

    Finset.image (fun ⟨r, s⟩ =>
      let D' := D.set i r
      let D'' := D'.set j s

      Nat.ofDigits 10 D''
    ) (Finset.product allowed_replacements_r allowed_replacements_s)

  (transformed_numbers.filter Nat.Prime).card


def oeis_346064_conjecture_0 : Prop := ∀ n, 10 ≤ n → A346064 n > 0

end OpenConjectures.NumberTheory.OeisA346064
