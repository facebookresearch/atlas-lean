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
OeisA281939: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

open Int Nat Finset

namespace OpenConjectures.NumberTheory.OeisA281939









noncomputable def A281939 (n : ℕ) : ℕ :=
  let B : ℕ := n.sqrt
  let n_int : ℤ := n
  let S_nat : Finset ℕ := Finset.range (B + 1)
  let S_int : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)

  let Candidates : Finset (((ℕ × ℕ) × ℕ) × ℤ) :=
    (S_nat.product S_nat).product S_nat |>.product S_int
  (Candidates.filter fun p =>

    let x := p.fst.fst.fst;
    let y := p.fst.fst.snd;
    let z := p.fst.snd;
    let w := p.snd;
    let x_z : ℤ := x;
    let y_z : ℤ := y;
    let z_z : ℤ := z;

    let is_perfect_square (k : ℤ) : Prop := k ≥ 0 ∧ Int.sqrt k * Int.sqrt k = k;


    x_z^2 + y_z^2 + z_z^2 + w^2 = n_int ∧

    is_perfect_square (x_z - y_z) ∧

    is_perfect_square (3 * z_z + w)
  ).card

open BigOperators






def oeis_281939_conjecture_i : Prop := ∀ n : ℕ, A281939 n > 0

end OpenConjectures.NumberTheory.OeisA281939
