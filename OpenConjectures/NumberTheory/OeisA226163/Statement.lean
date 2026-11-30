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
OeisA226163: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
@[expose] public section

open Matrix Nat Int

namespace OpenConjectures.NumberTheory.OeisA226163











noncomputable def A226163 (n : ℕ) : ℤ :=
  if _h : n < 2 then 0 else



  let p : ℕ := Nat.nth Nat.Prime (n - 1)


  let m : ℕ := (p - 1) / 2


  let C : ℤ := m.factorial.cast


  let M : Matrix (Fin m) (Fin m) ℤ := fun i j =>

    let i' : ℤ := (i.val + 1).cast
    let j' : ℤ := (j.val + 1).cast


    let arg : ℤ := i' * i' - C * j'


    jacobiSym arg p

  M.det

set_option linter.unusedVariables false in



def oeis_226163_conjecture_0 (n : ℕ) (h_n : 2 ≤ n) : Prop :=
  A226163 n = 0 ↔ Nat.nth Nat.Prime (n - 1) % 4 = 3

end OpenConjectures.NumberTheory.OeisA226163
