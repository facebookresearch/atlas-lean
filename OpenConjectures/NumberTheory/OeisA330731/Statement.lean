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
OeisA330731: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Filter
public import Mathlib.Topology.MetricSpace.Basic
@[expose] public section

open List Nat Filter Real

namespace OpenConjectures.NumberTheory.OeisA330731











noncomputable def A330731 : ℕ → ℕ
| n =>

  let S : List ℕ := List.ofFn (fun i : Fin n => A330731 i.val)


  let count_sublist (P S : List ℕ) : ℕ :=
    (List.tails S).countP (fun l => P.isPrefixOf l)


  let rec check_tail (L_len : ℕ) : Option ℕ :=
    match L_len with
    | 0 => none
    | L' + 1 =>
      let L := L' + 1


      let T := S.drop (n - L)
      let P0 := T ++ [0]
      let P1 := T ++ [1]

      let N0 := count_sublist P0 S
      let N1 := count_sublist P1 S
      if N0 ≠ N1 then

        if N0 < N1 then some 0 else some 1
      else

        check_tail L'

  let max_L := n.pred
  match check_tail max_L with
  | some d => d
  | none =>

    let N0_empty := count_sublist [0] S;
    let N1_empty := count_sublist [1] S;
    if N0_empty ≠ N1_empty then

      if N0_empty < N1_empty then 0 else 1
    else

      0



/-- Recursion on suffix length used by `A330731` to compare extension counts. -/
add_decl_doc A330731.check_tail

attribute [nolint defsWithUnderscore] A330731.check_tail









@[nolint defsWithUnderscore]
noncomputable def OEIS_count_word (w : List ℕ) (N : ℕ) : ℕ :=
  if N ≥ w.length then
    let S := List.ofFn (fun i : Fin N => A330731 i.val);
    (List.tails S).countP (fun l => w.isPrefixOf l)
  else 0




@[nolint defsWithUnderscore]
noncomputable def A330731_asymptotic_freq (w : List ℕ) : Prop :=
  let k := w.length;
  let expected_freq : Real := 1 / (2^k : ℝ);
  Tendsto
    (fun (N : ℕ) =>
      (OEIS_count_word w N : ℝ) / ((max 1 (N - k + 1)) : ℝ))
    atTop
    (nhds expected_freq)






@[nolint defsWithUnderscore]
def is_normal_A330731 : Prop :=
  ∀ (w : List ℕ), w.length > 0 ∧ (∀ x ∈ w, x = 0 ∨ x = 1) →
  A330731_asymptotic_freq w




@[nolint defsWithUnderscore]
def oeis_330731_conjecture_0 : Prop := is_normal_A330731

end OpenConjectures.NumberTheory.OeisA330731
