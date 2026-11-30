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
# Erdős Problem 569
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

open SimpleGraph

namespace OpenConjectures.Combinatorics.ErdosProblem569

/-! Source record `FC-ErdosProblem569`, ported from FormalConjectures
`ErdosProblems/569.lean` (`theorem erdos_569`) and checked against
erdosproblems.com/569. `graphPairRamsey` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`); `cycleGraph` is Mathlib's. The source asks to
determine the optimal constant but proposes no candidate. This module therefore
provides a candidate-checking interface; the registered target is the
optimality predicate `IsOptimalConstant`, with no asserted value.
Status: unknown (not independently reverified). -/

/-- `C` is an admissible linear coefficient for Ramsey numbers against
`C_{2k+1}`. -/
def IsAdmissibleConstant (k : ℕ) (C : ℝ) : Prop :=
  0 < C ∧
    ∀ (m : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ v, 0 < H.degree v) →
      H.edgeSet.ncard = m →
      (graphPairRamsey (cycleGraph (2 * k + 1)) H : ℝ) ≤ C * m

/-- `C` is the least admissible linear coefficient for Ramsey numbers against
`C_{2k+1}`. This checks a proposed answer without asserting one exists. -/
def IsOptimalConstant (k : ℕ) (C : ℝ) : Prop :=
  IsAdmissibleConstant k C ∧
    ∀ D : ℝ, IsAdmissibleConstant k D → C ≤ D

end OpenConjectures.Combinatorics.ErdosProblem569
