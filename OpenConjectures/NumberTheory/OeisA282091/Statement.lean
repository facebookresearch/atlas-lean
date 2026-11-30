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
OeisA282091: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Nat Int Finset

namespace OpenConjectures.NumberTheory.OeisA282091










def is_perfect_cube (m : ℤ) : Prop := ∃ k : ℤ, m = k ^ 3



noncomputable instance decidable_is_perfect_cube (m : ℤ) : Decidable (is_perfect_cube m) :=
  Classical.dec _

noncomputable def A282091 (n : ℕ) : ℕ :=
  let B := n.sqrt + 1
  let R := Finset.range B
  let is_square (m : ℕ) : Prop := m.sqrt * m.sqrt = m

  let search_space := R.product R |>.product R
  search_space.filter (fun p : (ℕ × ℕ) × ℕ =>
    let x := p.fst.fst
    let y := p.fst.snd
    let z := p.snd
    let sum_xyz_sq := x^2 + y^2 + z^2
    let w_sq := n - sum_xyz_sq

    sum_xyz_sq ≤ n ∧

    is_square w_sq ∧

    x ≥ y ∧ y ≤ z ∧

    (x % 2 = y % 2) ∧

    is_perfect_cube ((x : ℤ) + (y : ℤ) - (z : ℤ))
  )
  |>.card








def oeis_282091_conjecture_0 : Prop :=
  (∀ n : ℕ, A282091 n > 0) ∧

  (∀ n : ℕ, ∃ x y z w : ℕ,
      n = x^2 + y^2 + z^2 + w^2 ∧
      x ≤ y ∧ y ≤ z ∧
      is_perfect_cube ((x : ℤ) + (y : ℤ) - (z : ℤ)))

end OpenConjectures.NumberTheory.OeisA282091
