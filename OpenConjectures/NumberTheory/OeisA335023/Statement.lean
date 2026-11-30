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
OeisA335023: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Coprime.Basic
@[expose] public section

open Nat Int Finset

namespace OpenConjectures.NumberTheory.OeisA335023






def F_aux (n : ℕ) : ℤ :=
  if n < 2 then 0 else
  Finset.sum (Icc 2 n) <| fun k : ℕ =>
    let n_fact : ℤ := n.factorial
    let k_int : ℤ := k

    let quotient : ℤ := n_fact / k_int
    quotient * (if k % 2 = 0 then 1 else -1)






def a (n : ℕ) : ℕ :=
  let A334958 (m : ℕ) : ℕ := Int.gcd (F_aux (m + 1)) (F_aux m)
  let g_n := A334958 n
  let g_n_plus_1 := A334958 (n + 1)

  if g_n = 0 then 0 else g_n_plus_1 / g_n

set_option linter.unusedVariables false in


def oeis_335023_conjecture_0 (n : ℕ) (h : n > 0) : Prop := a n = 1 ↔ Nat.Prime (n + 1)

end OpenConjectures.NumberTheory.OeisA335023
