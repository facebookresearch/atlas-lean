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
OeisA333565: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section

open Nat Int BigOperators

namespace OpenConjectures.NumberTheory.OeisA333565










def A333565 (n : ℕ) : ℕ :=

  let b_coeff (m : ℕ) : ℤ := (2 ^ m * (2 * m).choose m : ℕ)

  let d_coeff (n_idx : ℕ) : ℤ :=
    (Finset.range (n_idx + 1)).sum fun k =>
      (-1 : ℤ) ^ k * b_coeff (n_idx - k)

  let a_n_int : ℤ := d_coeff n + 4 * if n = 0 then 0 else d_coeff (n - 1)

  a_n_int.toNat

set_option linter.unusedVariables false in





def oeis_A333565_conjecture_strong_gauss_congruence (p n k : ℕ) (hp : Nat.Prime p)
    (hp3 : 3 ≤ p) (hn : n > 0) (hk : k > 0) : Prop :=
  (A333565 (n * p ^ k) : ℤ) ≡ (A333565 (n * p ^ (k - 1)) : ℤ) [ZMOD (↑p ^ (3 * k) : ℤ)]

end OpenConjectures.NumberTheory.OeisA333565
