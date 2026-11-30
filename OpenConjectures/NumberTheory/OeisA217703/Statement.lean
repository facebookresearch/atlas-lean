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
OeisA217703: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Int
open Polynomial

namespace OpenConjectures.NumberTheory.OeisA217703







def A217703 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => 0
  | k + 2 =>


    let m : ℤ := (k + 1 : ℕ)
    let a_k_plus_1 : ℤ := A217703 (k + 1)
    let a_k : ℤ := A217703 k
    (2 * m * (m + 1)) * a_k_plus_1 - (m ^ 4) * a_k






noncomputable def Sn (n : ℕ) : Polynomial ℤ :=
  match n with
  | 0 => 1
  | 1 => X
  | k + 2 =>

    let m : ℕ := k + 1
    let Sm : Polynomial ℤ := Sn m
    let S_m_minus_1 : Polynomial ℤ := Sn k
    let m_int : ℤ := m
    let coeff_int : ℤ := 2 * m_int * (m_int + 1)
    let coeff_poly : Polynomial ℤ := Polynomial.X + Polynomial.C coeff_int
    coeff_poly * Sm - Polynomial.C (m_int ^ 4) * S_m_minus_1





def oeis_217703_conjecture_i : Prop :=
  ∀ (n : ℕ), 1 ≤ n → Irreducible (Polynomial.map (Int.castRingHom ℚ) (Sn n))

end OpenConjectures.NumberTheory.OeisA217703
