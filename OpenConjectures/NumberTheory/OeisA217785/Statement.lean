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
OeisA217785: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.ZMod.Basic
@[expose] public section

open scoped Nat.Prime
open Set Polynomial

namespace OpenConjectures.NumberTheory.OeisA217785








noncomputable def A217785 (n : ℕ) : ℕ :=
  let P_n (s : ℕ) : ℕ := Finset.sum (Finset.range n) fun k => (k + 1) * s ^ k
  let S : Set ℕ := {s | n < s ∧ Nat.Prime (P_n s)}
  sInf S



noncomputable def s_poly (n : ℕ) : Polynomial ℤ :=
  Finset.sum (Finset.range (n + 1)) fun k => C (k + 1 : ℤ) * X ^ k








def oeis_217785_conjecture_1 : Prop :=
  (∀ (n : ℕ), 1 ≤ n → Irreducible (map (Int.castRingHom ℚ) (s_poly n)))
  ∧

  (∀ (n : ℕ), 1 ≤ n →
    ( (∀ (p : ℕ), Nat.Prime p → ¬ Irreducible (map (Int.castRingHom (ZMod p)) (s_poly n)))
      ↔
      (∃ (k : ℕ), 0 < k ∧ n = 8 * k * (k + 1))
    )
  )

end OpenConjectures.NumberTheory.OeisA217785
