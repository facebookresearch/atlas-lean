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
OeisA329073: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section

open Nat Finset
open scoped BigOperators

namespace OpenConjectures.NumberTheory.OeisA329073









def T_coeff (k : ℕ) (b c : ℤ) : ℤ :=
  (range (k / 2 + 1)).sum fun i : ℕ =>
    let choose_term : ℤ := (k.choose i).cast * ((k - i).choose i).cast
    let b_pow : ℤ := b ^ (k - 2 * i)
    let c_pow : ℤ := c ^ i
    choose_term * b_pow * c_pow






def A329073 (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | N@(_ + 1) =>
    let N_int : ℤ := N.cast
    let sum_val : ℤ := (range N).sum fun k : ℕ =>
      let k_int : ℤ := k.cast
      let coeff_a : ℤ := T_coeff k 4 1
      let coeff_b : ℤ := T_coeff k 1 (-1)
      let term_1 := (40 * k_int + 13)
      let term_2 := (-1 : ℤ) ^ k
      let term_3_exp : ℕ := N - 1 - k
      let term_3 := (50 : ℤ) ^ term_3_exp
      term_1 * term_2 * term_3 * coeff_a * (coeff_b ^ 2)
    sum_val / N_int






def A329073_b (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | N@(_ + 1) =>
    let N_int : ℤ := N.cast
    let sum_val : ℤ := (range N).sum fun k : ℕ =>
      let k_int : ℤ := k.cast
      let coeff_a : ℤ := T_coeff k 4 1
      let coeff_b : ℤ := T_coeff k 1 (-1)
      let term_1 := (40 * k_int + 27)
      let term_3_exp : ℕ := N - 1 - k
      let term_3 := ((-6) : ℤ) ^ term_3_exp
      term_1 * term_3 * coeff_a * (coeff_b ^ 2)
    sum_val / N_int








def oeis_329073_conjecture_2_i : Prop := ∀ (n : ℕ), 0 < n →
  (A329073_b n = A329073_b n) ∧












  ((n.cast : ℤ) ∣ ( (range n).sum fun k : ℕ =>
    let k_int : ℤ := k.cast
    let coeff_a : ℤ := T_coeff k 4 1
    let coeff_b : ℤ := T_coeff k 1 (-1)
    let term_1 := (40 * k_int + 27)
    let term_3_exp : ℕ := n - 1 - k
    let term_3 := ((-6) : ℤ) ^ term_3_exp
    term_1 * term_3 * coeff_a * (coeff_b ^ 2) )) ∧

  (A329073_b n % 2 = 1 ↔ Nat.isPowerOfTwo n)

end OpenConjectures.NumberTheory.OeisA329073
