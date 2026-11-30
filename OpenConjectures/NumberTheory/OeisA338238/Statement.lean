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
OeisA338238: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

open Nat List Finset

namespace OpenConjectures.NumberTheory.OeisA338238





@[nolint defsWithUnderscore]
def chi_P (k : ℕ) : ℕ := if k.Prime then 1 else 0


@[nolint defsWithUnderscore]
def list_dot_product (xs ys : List ℕ) : ℕ :=
  (xs.zipWith (fun a b => a * b) ys).sum



@[nolint defsWithUnderscore]
def b_vec (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => chi_P (i.val + 1))




@[nolint defsWithUnderscore]
def cyclic_autocorrelation (n j : ℕ) : ℕ :=
  let b_n := b_vec n
  list_dot_product b_n (b_n.rotate (n - j))







noncomputable def A338238 (n : ℕ) : ℕ :=
  if _h_n : n ≥ 2 then

    let rotations : List ℕ := (List.range n).tail

    let M : ℕ := (rotations.map (cyclic_autocorrelation n)).maximum.getD 0


    rotations.find? (fun j => cyclic_autocorrelation n j = M) |>.getD 0
  else

    1


@[nolint defsWithUnderscore]
noncomputable def Nat_primorial (n : ℕ) : ℕ :=
  (Finset.filter (fun p => p.Prime) (Finset.range (n + 1))).prod id


noncomputable def freq (N v : ℕ) : ℕ :=
  ((Finset.Icc 2 N).filter (fun n => A338238 n = v)).card











@[nolint defsWithUnderscore]
def A338238_frequent_primorial_conjecture : Prop :=
  ∀ᶠ N in Filter.atTop, ∀ v ∈ Finset.range (N + 1),
    (∀ w ∈ Finset.range (N + 1), freq N w ≤ freq N v) →
      ∃ m : ℕ, v = Nat_primorial m

end OpenConjectures.NumberTheory.OeisA338238
