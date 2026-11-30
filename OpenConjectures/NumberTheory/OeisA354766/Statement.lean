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
OeisA354766: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Coprime.Basic
@[expose] public section

open Int Finset
open scoped BigOperators

namespace OpenConjectures.NumberTheory.OeisA354766





def count_solutions_pair (a b : ℤ) : ℕ :=
  let v : ℤ := 2 * b - a * a
  if v < 0 then 0
  else
    let s := v.sqrt
    if s * s = v then
      if v = 0 then 1
      else 2
    else 0


noncomputable def count_solutions_triple (x y : ℤ) : ℕ :=
  if y < 0 then 0
  else if x * x > 3 * y then 0
  else
    let m : ℤ := y.sqrt
    Finset.Icc (-m) m |>.sum fun c => count_solutions_pair (x - c) (y - c * c)







noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let n_int : ℤ := n
    let n_sq : ℤ := n_int * n_int

    let m_d : ℤ := n_int
    let range_d : Finset ℤ := Finset.Icc (-m_d) m_d
    let total_solutions : ℕ := range_d.sum fun d => count_solutions_triple (n_int - d)
      (n_sq - d * d)
    total_solutions / 4

open Nat
open scoped Nat






def oeis_354766_conjecture_1_multiplicative : Prop :=
  a 1 = 1 ∧ (∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n)

end OpenConjectures.NumberTheory.OeisA354766
