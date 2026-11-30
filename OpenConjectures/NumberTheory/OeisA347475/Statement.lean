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
OeisA347475: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

open Nat Filter Finset

namespace OpenConjectures.NumberTheory.OeisA347475





def only_odd_digits (n : ℕ) : Prop :=
  (Nat.digits 10 n).all (fun d => d % 2 = 1)



noncomputable instance only_odd_digits_decidable (n : ℕ) :
    Decidable (only_odd_digits n) := Classical.propDecidable _


def is_A347475_term (k : ℕ) : Prop :=
  k > 0 ∧ only_odd_digits k ∧ only_odd_digits (k * (k + 1) / 2)



noncomputable instance is_A347475_term_decidable (k : ℕ) :
    Decidable (is_A347475_term k) := Classical.propDecidable _


noncomputable def A355276 (L : ℕ) : ℕ :=
  if L = 0 then 0 else
  (Finset.filter is_A347475_term (Ico (10^(L - 1)) (10^L))).card






def oeis_347475_conjecture_0 : Prop := Tendsto A355276 atTop atTop

end OpenConjectures.NumberTheory.OeisA347475
