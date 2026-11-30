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
OeisA122589: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
@[expose] public section

open Int

namespace OpenConjectures.NumberTheory.OeisA122589










def a (n : ℕ) : ℕ :=
  let rec a_int : ℕ → ℤ := fun n =>
    match n with
    | 0 => 1
    | 1 => 11
    | 2 => 76
    | 3 => 425
    | 4 => 2109
    | 5 => 9709
    | k + 6 =>
      11 * a_int (k + 5)
      - 45 * a_int (k + 4)
      + 84 * a_int (k + 3)
      - 70 * a_int (k + 2)
      + 21 * a_int (k + 1)
      - a_int k
  (a_int n).toNat



/-- ℤ-valued recurrence evaluated before `a` applies `Int.toNat`. -/
add_decl_doc a.a_int

attribute [nolint defsWithUnderscore] a.a_int

open Polynomial









@[nolint defsWithUnderscore]
def oeis_a122589_conjecture_0 : Prop :=
  (C (1 : ℝ) - C (11 : ℝ) * X + C (45 : ℝ) * X^2 - C (84 : ℝ) * X^3 +
    C (70 : ℝ) * X^4 - C (21 : ℝ) * X^5 + C (1 : ℝ) * X^6)
    = Finset.prod (Finset.range 6)
        (fun k : ℕ => C (1 : ℝ) - C (4 * Real.cos (Real.pi * (k.succ : ℝ) / 13) ^ 2) * X)

end OpenConjectures.NumberTheory.OeisA122589
