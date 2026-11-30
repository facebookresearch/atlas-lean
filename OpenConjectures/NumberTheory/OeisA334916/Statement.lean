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
OeisA334916: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Int.Log
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice.Nat
@[expose] public section

open Nat List Set Function

namespace OpenConjectures.NumberTheory.OeisA334916











def baseless_value_list (D : List ℕ) : ℕ :=
  match D with
  | [] => 0
  | [_] => 0
  | d_k :: ds_rest =>

    let initial_state : ℕ × ℕ := (d_k, d_k)

    let V_0_and_d_0 : ℕ × ℕ := ds_rest.foldl
      (fun state d_curr =>
        let (V_prev, d_prev_mult) := state

        (V_prev * d_prev_mult + d_curr, d_curr)
      ) initial_state
    let (V₀, d₀) := V_0_and_d_0

    V₀ * d₀





def is_baseless (b A : ℕ) : Prop :=

  baseless_value_list ((digits b A).reverse) = A




def BaselessSet (n : ℕ) : Set ℕ :=
  { A : ℕ | A > 1 ∧ is_baseless n A }

open scoped Classical in




noncomputable def A334916 (n : ℕ) : ℕ :=
  if n < 4 then
    0
  else
    sInf (BaselessSet n)







def oeis_334916_conjecture_0 : Prop :=
  (∃! A, A > 1 ∧ is_baseless 6 A) ∧ (∃! A, A > 1 ∧ is_baseless 10 A) ∧


    (∃ n > 1, n ≠ 6 ∧ n ≠ 10 ∧ (∃! A, A > 1 ∧ is_baseless n A))

end OpenConjectures.NumberTheory.OeisA334916
