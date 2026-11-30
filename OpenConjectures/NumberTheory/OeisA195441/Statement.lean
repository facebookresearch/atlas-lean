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
OeisA195441: source prose is omitted.
Sources and historical review labels are recorded in provenance/open-conjectures.json.
-/


module

public import Mathlib.Algebra.Lie.SerreConstruction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.AperiodicOrder.Delone.Basic
public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.SetTheory.ZFC.PSet

@[expose] public section

open Polynomial Rat Finset Nat UniqueFactorizationMonoid

namespace OpenConjectures.NumberTheory.OeisA195441









noncomputable def A195441 (n : ℕ) : ℕ :=
  let N := n + 1

  let B_num : ℚ := _root_.bernoulli N

  let P : ℚ[X] := Polynomial.bernoulli N - C B_num

  (range (N + 1)).lcm fun k => (P.coeff k).den









@[nolint defsWithUnderscore]
def oeis_a195441_conjecture_set_of_solutions : Prop :=
  { n : ℕ | 1 ≤ n ∧ A195441 (n - 1) = radical (n + 1) } =
    ↑({3, 5, 8, 9, 11, 27, 29, 35, 59} : Finset ℕ)

end OpenConjectures.NumberTheory.OeisA195441
