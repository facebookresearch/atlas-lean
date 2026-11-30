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
Adapted from google-deepmind/formal-conjectures.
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
# Erdős Problem 1145
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Nth
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import MathlibExt.Combinatorics.Additive.Convolution

@[expose] public section

open Filter

open scoped Pointwise Set Topology

namespace OpenConjectures.NumberTheory.ErdosProblem1145

open AdditiveCombinatorics

/-! Source record `FC-ErdosProblem1145`, ported from FormalConjectures
`ErdosProblems/1145.lean` (`theorem erdos_1145`) and checked against
erdosproblems.com/1145. The sum convolution and indicator are
reused from MathlibExt; `Nat.nth` is Mathlib's. The cross-file test
against `Erdos28` is dropped; the source answer wrapper is dropped.
Status: open. -/

/-- Erdős–Sárközy: ratio-tending-to-one additive complements have unbounded
representation counts. -/
def Erdos1145Prop : Prop :=
  ∀ ⦃A B : Set ℕ⦄ (_ : A.Infinite) (_ : B.Infinite),
    Tendsto (fun n ↦ (Nat.nth (· ∈ A) n : ℝ) / (Nat.nth (· ∈ B) n : ℝ)) atTop (𝓝 1) →
    (∀ᶠ n in atTop, n ∈ A + B) →
    limsup (fun n => (sumConv (R := ℕ) (𝟙_ A) (𝟙_ B) n : ℕ∞)) atTop = ⊤

/-- The Erdős–Sárközy conjecture on additive complements. -/
def conjecture : Prop := Erdos1145Prop

end OpenConjectures.NumberTheory.ErdosProblem1145
