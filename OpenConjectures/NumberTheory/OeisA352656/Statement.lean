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
OeisA352656: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

open Nat BigOperators

namespace OpenConjectures.NumberTheory.OeisA352656







def A352656_num_prod (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod fun i =>
    (3 * n + i - 1).factorial * (i - 1).factorial




def A352656_den_prod (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).prod fun i =>
    (2 * n + i - 1).factorial * (n + i - 1).factorial









def A352656 (n : ℕ) : ℕ :=
  if n = 0 then
    1
  else
    A352656_num_prod n / A352656_den_prod n




def superfactorial (n : ℕ) : ℕ :=
  (Finset.range n).prod fun k => k.factorial





def F (a b c : ℕ) : ℕ :=
  let num := superfactorial a * superfactorial b * superfactorial c * superfactorial (a + b + c)
  let den := superfactorial (a + b) * superfactorial (a + c) * superfactorial (b + c)
  num / den

set_option linter.unusedVariables false in






def oeis_A352656_conjecture_1 (p : ℕ) (hp : p.Prime) (r : ℕ) (hr : 0 < r) (a b c : ℕ) : Prop :=
  (F (a * p ^ r) (b * p ^ r) (c * p ^ r) : ℤ) ≡
  (F (a * p ^ (r - 1)) (b * p ^ (r - 1)) (c * p ^ (r - 1)) : ℤ) ^ p
    [ZMOD (p ^ (4 * r) : ℤ)]

end OpenConjectures.NumberTheory.OeisA352656
