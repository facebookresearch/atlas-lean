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
OeisA336982: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
@[expose] public section

open Nat Finset ZMod
open scoped BigOperators

namespace OpenConjectures.NumberTheory.OeisA336982








def T_coeff (k : ℕ) (b c : ℕ) : ℚ :=
  Finset.sum (range (k / 2 + 1)) fun i =>
    (choose k i : ℚ) * (choose (k - i) i : ℚ) * (b : ℚ) ^ (k - 2 * i) * (c : ℚ) ^ i







noncomputable def a (n : ℕ) : ℕ :=
  if _h : n > 1 then
    let N : ℚ :=
      Finset.sum (range n) fun k =>
        ((540 * k + 137) : ℚ) *
        (3136 : ℚ) ^ (n - 1 - k) *
        (choose (2 * k) k : ℚ) *
        T_coeff k 2 81 *
        T_coeff k 14 81
    let D : ℚ := (2 * n : ℚ) * (choose (2 * n) n : ℚ)


    (N / D).floor.toNat
  else
    0







def T_coeff_int (k : ℕ) (b c : ℕ) : ℤ :=
  Finset.sum (range (k / 2 + 1)) fun i =>
    (choose k i : ℤ) * (choose (k - i) i : ℤ) * (b : ℤ) ^ (k - 2 * i) * (c : ℤ) ^ i




def S_sum (p : ℕ) : ℤ :=
  Finset.sum (range p) fun k =>
    (choose (2 * k) k : ℤ) * T_coeff_int k 2 81 * T_coeff_int k 14 81

set_option linter.unusedVariables false in














def oeis_A336982_conjecture_3 (p : ℕ) [hp : Fact p.Prime] (h_prime_gt_7 : p > 7) : Prop :=
  let S := S_sum p;
  let lg (a : ℤ) := legendreSym p a;
  (
    lg (-30 : ℤ) = -1 → S ≡ 0 [ZMOD (p ^ 2 : ℤ)]
  ) ∧
  (
    lg 2 = 1 ∧ lg 3 = 1 ∧ lg 5 = 1 →
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 30 * y ^ 2) →
    ∃  x y : ℤ, (p : ℤ) = x ^ 2 + 30 * y ^ 2 ∧
    S ≡ lg (-1 : ℤ) * (4 * x ^ 2 - 2 * p.cast) [ZMOD (p ^ 2 : ℤ)]
  ) ∧
  (
    lg 3 = 1 ∧ lg 2 = -1 ∧ lg 5 = -1 →
    (∃ x y : ℤ, (p : ℤ) = 3 * x ^ 2 + 10 * y ^ 2) →
    ∃ x y : ℤ, (p : ℤ) = 3 * x ^ 2 + 10 * y ^ 2 ∧
    S ≡ lg (-1 : ℤ) * (2 * p.cast - 12 * x ^ 2) [ZMOD (p ^ 2 : ℤ)]
  ) ∧
  (
    lg 2 = 1 ∧ lg 3 = -1 ∧ lg 5 = -1 →
    (∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + 15 * y ^ 2) →
    ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + 15 * y ^ 2 ∧
    S ≡ lg (-1 : ℤ) * (8 * x ^ 2 - 2 * p.cast) [ZMOD (p ^ 2 : ℤ)]
  ) ∧
  (
    lg 5 = 1 ∧ lg 2 = -1 ∧ lg 3 = -1 →
    (∃ x y : ℤ, (p : ℤ) = 5 * x ^ 2 + 6 * y ^ 2) →
    ∃ x y : ℤ, (p : ℤ) = 5 * x ^ 2 + 6 * y ^ 2 ∧
    S ≡ lg (-1 : ℤ) * (20 * x ^ 2 - 2 * p.cast) [ZMOD (p ^ 2 : ℤ)]
  )

end OpenConjectures.NumberTheory.OeisA336982
