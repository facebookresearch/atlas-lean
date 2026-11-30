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
OeisA341092: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

open Nat

namespace OpenConjectures.NumberTheory.OeisA341092












def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let k : ℕ := (n + 1) / 2
    if n % 2 = 1 then

      (k + 2) ^ 2 - 2
    else

      (k + 3) ^ 2 - 4









def row_contains_ap_length_four (n : ℕ) : Prop :=
  ∃ i j k l : ℕ,
    i < j ∧ j < k ∧ k < l ∧
    l ≤ n ∧
    let a_coef := Nat.choose n i;
    let b_coef := Nat.choose n j;
    let c_coef := Nat.choose n k;
    let d_coef := Nat.choose n l;
    (2 * b_coef = a_coef + c_coef) ∧ (2 * c_coef = b_coef + d_coef)






def A341092_conjecture_2 : Prop := ∀ (n : ℕ), ¬row_contains_ap_length_four n

def IsA341092Row (n : ℕ) : Prop := ∃ k : ℕ, k > 0 ∧ a k = n




def RowHas3TermAP (n : ℕ) : Prop :=
  n > 0 ∧ ∃ (k1 k2 k3 : ℕ),
    k1 < k2 ∧ k2 < k3 ∧ k3 ≤ n ∧
    Nat.choose n k1 + Nat.choose n k3 = 2 * Nat.choose n k2




def RowHas4TermAP (n : ℕ) : Prop :=
  n > 0 ∧ ∃ (k1 k2 k3 k4 : ℕ),
    k1 < k2 ∧ k2 < k3 ∧ k3 < k4 ∧ k4 ≤ n ∧

    (Nat.choose n k1 + Nat.choose n k3 = 2 * Nat.choose n k2) ∧
    (Nat.choose n k2 + Nat.choose n k4 = 2 * Nat.choose n k3)










def oeis_a341092_conjecture : Prop := (∀ n : ℕ, n > 0 → (RowHas3TermAP n ↔ n = 19 ∨ IsA341092Row n))
  ∧ (∀ n : ℕ, ¬ RowHas4TermAP n)

end OpenConjectures.NumberTheory.OeisA341092
