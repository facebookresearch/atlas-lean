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
Historical source status: partially_solved; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 1082
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.MetricSpace.Defs
public import MathlibExt.Geometry.TwoD

@[expose] public section

open scoped Finset

namespace OpenConjectures.Geometry.ErdosProblem1082

/-! Source record `FC-ErdosProblem1082`, ported from FormalConjectures
`ErdosProblems/1082.lean` (`theorem erdos_1082.parts.i`, `parts.ii`) and
checked against erdosproblems.com/1082. The global lower bound is the open
target `globalLowerBound`; the stronger single-point claim is the disproved
target `singlePointClaim`, with its negation the unregistered companion
`disprovedSinglePoint`. (`ℝ²` unfolds to `EuclideanSpace ℝ (Fin 2)` and the
geometry predicates reuse `Atlas.MathlibExt.Geometry.TwoD`.) Status: partially
solved (the global bound is open; the single-point version is resolved
false by Harborth's 8-point example). -/

/-- Szemerédi's conjecture: non-trilinear planar sets determine at least
`⌊n/2⌋` distinct distances (open). -/
def globalLowerBound : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (_ : EuclideanGeometry.NonTrilinear (A : Set (EuclideanSpace ℝ (Fin 2)))),
    A.card / 2 ≤ distinctDistances A

/-- The stronger single-point version (disproved). -/
def singlePointClaim : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))) (_ : A.Nonempty)
    (_ : EuclideanGeometry.NonTrilinear (A : Set (EuclideanSpace ℝ (Fin 2)))),
    ∃ (a : EuclideanSpace ℝ (Fin 2)) (_ : a ∈ A),
      A.card / 2 ≤ distinctDistancesFrom A a

/-- Its disproof (companion). -/
def disprovedSinglePoint : Prop := ¬ singlePointClaim

end OpenConjectures.Geometry.ErdosProblem1082
