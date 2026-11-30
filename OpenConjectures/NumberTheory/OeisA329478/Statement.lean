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
OeisA329478: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Defs
@[expose] public section

open Nat Finset

namespace OpenConjectures.NumberTheory.OeisA329478







def A329478_beta (k : ℕ) : ℚ :=
  (Finset.range (k + 1)).sum fun j => ((k.choose j : ℚ) ^ 2 * ((k + j).choose j : ℚ))






def A329478_t (k : ℕ) : ℚ :=
  (Finset.range (k / 2 + 1)).sum fun i =>
    let choose_vals : ℚ := (k.choose i : ℚ) * ((k - i).choose i : ℚ)
    let four_pow : ℚ := (4 : ℚ) ^ (k - 2 * i)
    let sign : ℚ := ((-1) : ℚ) ^ i
    sign * choose_vals * four_pow




noncomputable def A329478 (n : ℕ) : ℚ :=
  if n = 0 then 0
  else
    let numerator := Finset.sum (Finset.range n) fun k =>
      let k_q : ℚ := k
      let sign_k : ℚ := (-1) ^ k
      let factor : ℚ := 15 * k_q + 8
      sign_k * factor * (A329478_beta k) * (A329478_t k)
    let denom : ℚ := 2 * (n : ℚ)
    numerator / denom

set_option linter.unusedVariables false in







def oeis_329478_conjecture_0 (n : ℕ) (hn : 0 < n) : Prop := (A329478 n).isInt ∧
  (Odd (A329478 n).num ↔ Nat.isPowerOfTwo n)

end OpenConjectures.NumberTheory.OeisA329478
