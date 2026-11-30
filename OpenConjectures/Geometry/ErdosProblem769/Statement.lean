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
# Erdős Problem 769
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

open Filter
open scoped Topology

namespace OpenConjectures.Geometry.ErdosProblem769

/-! Source record `FC-ErdosProblem769`, ported from FormalConjectures
`ErdosProblems/769.lean` and checked against erdosproblems.com/769.
The placeholder answer wrapper is dropped. The pinned source records this
lower-bound question with `answer(False)`, so the registered target is the
negation of `c(n) ≫ n^n`; that refutation is an unrefereed claim not yet
adopted by erdosproblems.com/769. The broader request for good bounds on `c(n)`
remains open and is not formalized. Status: open. -/

/-- An axis-parallel homothetic copy of the standard `n`-cube. -/
structure Cube (n : ℕ) where
  /-- The lower corner of the cube. -/
  lower : Fin n → ℝ
  /-- The side length of the cube. -/
  side : ℝ

/-- Membership in the half-open cube `∏ j, [lower j, lower j + side)`. -/
def Cube.Mem {n : ℕ} (Q : Cube n) (x : Fin n → ℝ) : Prop :=
  ∀ j, Q.lower j ≤ x j ∧ x j < Q.lower j + Q.side

/-- Membership in the half-open unit cube `[0,1)^n`. -/
def InUnit {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j < 1

/-- A cube is nondegenerate and contained in the closed unit cube. -/
def Cube.InsideUnit {n : ℕ} (Q : Cube n) : Prop :=
  0 < Q.side ∧ ∀ j, 0 ≤ Q.lower j ∧ Q.lower j + Q.side ≤ 1

/-- `tiles` exactly decompose the unit `n`-cube into `k` homothetic cubes. -/
def IsTiling {n k : ℕ} (tiles : Fin k → Cube n) : Prop :=
  (∀ i, (tiles i).InsideUnit) ∧ ∀ x, InUnit x → ∃! i, (tiles i).Mem x

/-- Exactly `k` homothetic `n`-cubes can tile the unit `n`-cube. -/
def Admissible (n k : ℕ) : Prop :=
  ∃ tiles : Fin k → Cube n, IsTiling tiles

/-- `c` is the minimal cutoff `c(n)`. -/
def IsCutoff (n c : ℕ) : Prop :=
  (∀ k, c ≤ k → Admissible n k) ∧ (c = 0 ∨ ¬Admissible n (c - 1))

/-- Negation of the refuted lower bound: the cube-tiling cutoff does not
satisfy `c(n) ≫ n^n`. The pinned FormalConjectures source records this
question with `answer(False)`. -/
def conjecture : Prop :=
  ¬ ∃ A B N : ℕ, 0 < A ∧ 0 < B ∧
    ∀ n : ℕ, N ≤ n → ∃ c : ℕ, IsCutoff n c ∧ A * n ^ n ≤ B * c

end OpenConjectures.Geometry.ErdosProblem769
