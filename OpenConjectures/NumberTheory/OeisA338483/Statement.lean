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
OeisA338483: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Lattice.Nat
@[expose] public section

open Finset Nat Set

namespace OpenConjectures.NumberTheory.OeisA338483





noncomputable def tau (n : ℕ) : ℕ := (Nat.divisors n).card




noncomputable def A047983_count (m : ℕ) : ℕ :=
  let tau_m := tau m

  Finset.card ((Finset.Ico 1 m).filter (fun k : ℕ => tau k = tau_m))





noncomputable def a (n : ℕ) : ℕ :=

  sInf {m : ℕ | A047983_count m = n}




def oeis_338483_conjecture_0 : Prop := ∃ n : ℕ, n > 0 ∧ Nat.Prime (a n) ∧ a n > 31

end OpenConjectures.NumberTheory.OeisA338483
