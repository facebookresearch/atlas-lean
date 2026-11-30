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
OeisA337332: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Finset Nat

namespace OpenConjectures.NumberTheory.OeisA337332








def a (n : ℕ) : ℤ :=
  Finset.sum (range (n + 1)) fun k =>
    let m : ℕ := n - k;
    (n.choose k : ℤ) *
    ((n + k).choose k : ℤ) *
    ((2 * k).choose k : ℤ) *

    (centralBinom m : ℤ) *
    ((-8 : ℤ) ^ m)



def conjecture_sum (n : ℕ) : ℤ :=
  Finset.sum (range n) fun k =>
    let k_int : ℤ := k;

    let exp : ℕ := n - 1 - k;
    (-1 : ℤ) ^ k * (4 * k_int + 1) * (48 : ℤ) ^ exp * a k

set_option linter.unusedVariables false in







def oeis_337332_conjecture_2 (n : ℕ) (hn : n > 0) : Prop :=
  ∃ q : ℤ, (n : ℤ) * q = conjecture_sum n ∧ q > 0

open Finset Nat Int ZMod

set_option linter.unusedVariables false in







def oeis_337332_conjecture_4 (p : ℕ) (hp : Nat.Prime p) (hp_gt_3 : p > 3) : Prop := let P_sq : ℕ :=
  p ^ 2
    let R : Type := ZMod P_sq


    let neg_48_inv_zmod : R := ((-48 : ℤ) : R)⁻¹

    let S_p : R := Finset.sum (range p) fun k =>
      (a k : R) * (neg_48_inv_zmod ^ k)

    (p % 4 = 1 →
      ∃ (x y : ℤ),
        (p : ℤ) = x ^ 2 + 4 * y ^ 2 ∧ S_p = ((4 * x ^ 2 - 2 * p : ℤ) : R)
    ) ∧
    (p % 4 = 3 → S_p = 0)

end OpenConjectures.NumberTheory.OeisA337332
