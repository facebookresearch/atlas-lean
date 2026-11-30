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
OeisA194806: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Basic
@[expose] public section

open Finset Nat

namespace OpenConjectures.NumberTheory.OeisA194806





@[nolint defsWithUnderscore]
def set_prod (S : Finset ℕ) : Finset ℕ :=
  (S.product S).image fun p : ℕ × ℕ => p.fst * p.snd






noncomputable def a (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else
    let T_n := Icc 1 n

    let valid_subsets : Finset (Finset ℕ) :=
      T_n.powerset.filter (fun S : Finset ℕ => T_n ⊆ set_prod S)

    have T_n_is_valid : T_n ∈ valid_subsets := by
      apply mem_filter.mpr
      constructor

      · apply mem_powerset.mpr; rfl

      · intro k hk
        have one_le_n : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
        have h1 : 1 ∈ T_n := mem_Icc.mpr ⟨Nat.le_refl 1, one_le_n⟩


        simp only [set_prod, mem_image, Prod.exists]
        use k, 1
        constructor

        · exact mem_product.mpr ⟨hk, h1⟩

        · exact Nat.mul_one k
    have h_nonempty : valid_subsets.Nonempty := ⟨T_n, T_n_is_valid⟩
    let sizes := valid_subsets.image Finset.card

    have h_sizes_nonempty : sizes.Nonempty := h_nonempty.image Finset.card

    sizes.min' h_sizes_nonempty





@[nolint defsWithUnderscore]
def oeis_194806_conjecture_0 : Prop := ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    (a n : ℝ) / (Nat.primeCounting n : ℝ) ≤ C

end OpenConjectures.NumberTheory.OeisA194806
