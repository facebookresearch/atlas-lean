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
OeisA229232: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
@[expose] public section

open Nat List Finset

namespace OpenConjectures.NumberTheory.OeisA229232












noncomputable def A229232 (n : ℕ) : ℕ :=
  if _h_zero : n = 0 then 0
  else
    let N := n

    let l_n : List ℕ := (List.range N).map Nat.succ


    let all_perms : Finset (List ℕ) := l_n.permutations.toFinset


    let is_cyclic_prime_chain (p : List ℕ) : Prop :=

      let l_cyclic := p.rotate (N - 1)

      (p.zip l_cyclic).all (fun pair => Nat.Prime (pair.fst * pair.snd - 1))


    let good_perms : Finset (List ℕ) :=
      all_perms.filter fun p => decide (is_cyclic_prime_chain p)


    good_perms.card / (2 * N)




def oeis_a229232_conjecture_gt_zero (n : ℕ) : Prop := (n > 5 ∧ n ≠ 13) → A229232 n > 0

end OpenConjectures.NumberTheory.OeisA229232
