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
OeisA338489: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section

open Nat Int

namespace OpenConjectures.NumberTheory.OeisA338489








def a (n : ℕ) : ℤ :=

  let T (k : ℕ) : ℕ := k * (k + 1) / 2
  let N_nat := n.factorial



  let k0_numerator : ℕ := (8 * N_nat + 1).sqrt.pred
  let k0 : ℕ := k0_numerator / 2
  let T_k0_nat := T k0
  let T_k1_nat := T (k0 + 1)
  let N : ℤ := N_nat
  let T_k0 : ℤ := T_k0_nat
  let T_k1 : ℤ := T_k1_nat

  let d0 := abs (N - T_k0)
  let d1 := abs (N - T_k1)

  let t : ℤ :=
    if d0 < d1 then
      T_k0
    else if d1 < d0 then
      T_k1
    else
      if n = 2 then

        max T_k0 T_k1
      else


        T_k0
  N - t


def is_triangular (x : ℕ) : Prop :=
  ∃ k : ℕ, x = k * (k + 1) / 2






def oeis_338489_conjecture_0 : Prop :=
  ∀ n : ℕ, is_triangular n.factorial ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5

end OpenConjectures.NumberTheory.OeisA338489
