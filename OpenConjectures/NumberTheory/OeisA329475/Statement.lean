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
OeisA329475: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
@[expose] public section

open Nat Int ZMod Finset

namespace OpenConjectures.NumberTheory.OeisA329475









def T (n : ℕ) : ℕ :=
  Finset.sum (Finset.range (n / 2 + 1)) fun k => (n.choose k) * ((n - k).choose k)





def a (n : ℕ) : ℕ :=
  Finset.sum (Finset.range (n + 1)) fun k => (n.choose k) ^ 2 * T k * T (n - k)






noncomputable def S_ZMod (p : ℕ) [Fact p.Prime] : ZMod (p^2) :=
  let R := ZMod (p^2)

  let neg_4_inv : R := (-(4 : R))⁻¹
  Finset.sum (Finset.range p) fun k => (a k : R) * (neg_4_inv ^ k)

set_option linter.unusedVariables false in





noncomputable def S (p : ℕ) [Fact p.Prime] (h_odd : p ≠ 2) : ℤ :=
  (ZMod.val (S_ZMod p) : ℤ)









def oeis_329475_conjecture_1_full {p : ℕ} (hp : Fact p.Prime) (h_odd : p ≠ 2) : Prop :=
  (p % 12 = 1 → (∃ (x y : ℤ), (p : ℤ) = x^2 + 9 * y^2 ∧ S p h_odd ≡ 4 * x^2 - 2 * p [ZMOD p^2])) ∧
  (p % 12 = 5 → (∃ (x y : ℤ), (p : ℤ) = x^2 + y^2 ∧ x ≡ y [ZMOD 3] ∧
    S p h_odd ≡ 4 * x * y [ZMOD p^2])) ∧
  (p % 4 = 3 → S p h_odd ≡ 0 [ZMOD p^2])

end OpenConjectures.NumberTheory.OeisA329475
