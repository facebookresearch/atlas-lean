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
OeisA279056: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module


public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
@[expose] public section

open Nat Int Finset

namespace OpenConjectures.NumberTheory.OeisA279056








def A279056 (n : ℕ) : ℕ :=
  if n = 0 then 0 else

  let B : ℕ := n.sqrt + 1
  let R : Finset ℕ := range B

  let S := ((R.product R).product R).product R
  Finset.card <| S.filter fun p =>
    let w := p.fst.fst.fst
    let x := p.fst.fst.snd
    let y := p.fst.snd
    let z := p.snd

    let square_cond : Prop :=
      let val : ℤ := (x : ℤ)^3 + 4 * (y : ℤ) * (z : ℤ) * ((y : ℤ) - (z : ℤ))
      IsSquare val

    w > 0 ∧
    w^2 + x^2 + y^2 + z^2 = n ∧
    square_cond






def B_A279056 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
  let B : ℕ := n.sqrt + 1
  let R : Finset ℕ := range B
  let S := ((R.product R).product R).product R
  Finset.card <| S.filter fun p =>
    let w := p.fst.fst.fst
    let x := p.fst.fst.snd
    let y := p.fst.snd
    let z := p.snd


    let square_cond : Prop :=
      let val : ℤ := (x : ℤ)^3 + 8 * (y : ℤ) * (z : ℤ) * (2 * (y : ℤ) - (z : ℤ))
      IsSquare val

    w > 0 ∧
    w^2 + x^2 + y^2 + z^2 = n ∧
    square_cond

set_option linter.unusedVariables false in






def A279056_conjecture_ii (n : ℕ) (hn : n > 0) : Prop := 0 < B_A279056 n

end OpenConjectures.NumberTheory.OeisA279056
