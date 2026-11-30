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
OeisA189286: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA189286





def T_term (k : ℕ) : ℕ := (6 * k).choose (3 * k) * (3 * k).choose k







noncomputable def a (n : ℕ) : ℤ :=
  if _h : n = 0 then
    (-1 : ℤ)
  else
    let numerator_nat : ℕ := Finset.sum (range (n + 1)) fun k => T_term k * T_term (n - k)


    let denominator : ℤ := ((2 * n : ℤ) - 1) * ((3 * n).choose n : ℤ)

    (numerator_nat : ℤ) / denominator







def oeis_a189286_conjecture_0 (n : ℕ) : Prop := if n = 0 then True else
    let numerator_int : ℤ := Finset.sum (range (n + 1)) fun k => (T_term k : ℤ) *
      (T_term (n - k) : ℤ)
    let denominator : ℤ := ((2 * n : ℤ) - 1) * ((3 * n).choose n : ℤ)
    denominator ∣ numerator_int

end OpenConjectures.NumberTheory.OeisA189286
