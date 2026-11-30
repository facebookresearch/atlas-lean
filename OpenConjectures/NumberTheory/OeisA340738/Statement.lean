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
OeisA340738: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Filter
public import Mathlib.Topology.MetricSpace.Basic
@[expose] public section

open Nat
open Filter

namespace OpenConjectures.NumberTheory.OeisA340738












def A340738 : ℕ → ℕ
| 0 => 0
| 1 => 1
| 2 => 2
| n + 3 =>
  let k := n + 3

  let a_prev_3 := A340738 (k - 3)
  let a_prev_2 := A340738 (k - 2)
  let a_prev_1 := A340738 (k - 1)


  match k % 2 with
  | 0 =>

    let c1 := (k + 2) / 2
    let c3 := (k - 2) / 2

    c1 * a_prev_1 - a_prev_2 - c3 * a_prev_3
  | 1 =>

    2 * a_prev_1 + k * a_prev_2
  | _ => 0





def A340737 : ℕ → ℕ
| 0 => 0
| 1 => 3
| 2 => 5
| n + 3 =>
  let k := n + 3
  let b_prev_3 := A340737 (k - 3)
  let b_prev_2 := A340737 (k - 2)
  let b_prev_1 := A340737 (k - 1)
  match k % 2 with
  | 0 =>
    let c1 := (k + 2) / 2
    let c3 := (k - 2) / 2
    c1 * b_prev_1 - b_prev_2 - c3 * b_prev_3
  | 1 =>
    2 * b_prev_1 + k * b_prev_2
  | _ => 0






@[nolint defsWithUnderscore]
noncomputable
def sequence_of_fractions (n : ℕ) : ℝ :=
  (A340737 n : ℝ) / (A340738 n : ℝ)




@[nolint defsWithUnderscore]
def oeis_340738_conjecture_0 : Prop := Tendsto sequence_of_fractions atTop (nhds (Real.exp 1))

end OpenConjectures.NumberTheory.OeisA340738
