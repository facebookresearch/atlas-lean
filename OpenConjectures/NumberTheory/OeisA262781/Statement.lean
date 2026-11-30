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
OeisA262781: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient

@[expose] public section

open Nat

open scoped Nat.Prime

namespace OpenConjectures.NumberTheory.OeisA262781










def A262781 (n : ℕ) : ℕ :=


  let R_x := Finset.range (Nat.sqrt n + 1)
  let R_y_z := (Finset.range (n + 1)).product (Finset.range (n + 1))
  Finset.card <|
  (R_x.product R_y_z)
  |>.filter (fun p =>
    let x := p.fst
    let y := p.snd.fst
    let z := p.snd.snd

    0 < y ∧ y ≤ z ∧

    (y.Prime ∨ z.Prime) ∧

    x^2 + totient (y ^ 2) + totient (z ^ 2) = n
  )




def A262781_ones : Finset ℕ := {
  3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649
}






def oeis_262781_conjecture : Prop := (∀ n : ℕ, n > 6 → A262781 n > 0)
  ∧
  (∀ n : ℕ, A262781 n = 1 ↔ n ∈ A262781_ones)

def A262781_unit_set : Finset ℕ :=
  {3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649}







def oeis_A262781_conjecture_statement : Prop :=

  (∀ n : ℕ, 6 < n → 0 < A262781 n) ∧
  (∀ n : ℕ, A262781 n = 1 ↔ n ∈ A262781_unit_set) ∧

  (∀ n : ℕ, 4 < n →
    ∃ (p x y : ℕ),


      p.Prime ∧ 0 < x ∧ 0 < y ∧
      p ≤ x ∧ x ≤ y ∧
      totient (p ^ 2) + totient (x ^ 2) + totient (y ^ 2) = 2 * n)








def oeis_A262781_conjecture : Prop := oeis_A262781_conjecture_statement

end OpenConjectures.NumberTheory.OeisA262781
