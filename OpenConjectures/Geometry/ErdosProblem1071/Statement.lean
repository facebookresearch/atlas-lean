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
# Erdős Problem 1071
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Defs

@[expose] public section

namespace OpenConjectures.Geometry.ErdosProblem1071

/-! Source record `FC-ErdosProblem1071`, ported from FormalConjectures
`ErdosProblems/1071.lean` (`def SegmentsDisjoint`, `theorem
erdos_1071.parts.i`, `parts.ii`) and checked against erdosproblems.com/1071.
The `answer(True)` wrappers are dropped (`ℝ²` unfolds to
`EuclideanSpace ℝ (Fin 2)`). The conjunction is split into `finiteMaximal`
and `infiniteMaximal`. The infinite open-segment target matches Alexeev's
result; the finite closed-segment target excludes the endpoint contact
permitted by the cited source and needs a new source-fidelity audit. -/

/-- Two closed segments are disjoint when they have no point in common. -/
def SegmentsDisjoint (seg1 seg2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  Disjoint (segment ℝ seg1.1 seg1.2) (segment ℝ seg2.1 seg2.2)

/-- The corresponding relation for open segments, as used in the second
question. Endpoints may coincide because they are not part of either open
segment. -/
def OpenSegmentsDisjoint
    (seg1 seg2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : Prop :=
  Disjoint (openSegment ℝ seg1.1 seg1.2) (openSegment ℝ seg2.1 seg2.2)

/-- A finite maximal family of disjoint closed unit segments in the unit square.
The cited open-segment resolution does not establish this stronger target. -/
def finiteMaximal : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
    Maximal (fun T : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
      (∀ seg ∈ T, dist seg.1 seg.2 = 1 ∧
        seg.1 0 ∈ Set.Icc 0 1 ∧ seg.1 1 ∈ Set.Icc 0 1 ∧
        seg.2 0 ∈ Set.Icc 0 1 ∧ seg.2 1 ∈ Set.Icc 0 1) ∧
        (T : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).Pairwise
          SegmentsDisjoint) S

/-- A countably infinite maximal family of disjoint unit segments in a
region (established). -/
def infiniteMaximal : Prop :=
  ∃ (R : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
    IsOpen R ∧ IsConnected R ∧ S.Countable ∧ S.Infinite ∧
    Maximal (fun T : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) =>
      (∀ seg ∈ T, dist seg.1 seg.2 = 1 ∧ openSegment ℝ seg.1 seg.2 ⊆ R) ∧
      T.Pairwise OpenSegmentsDisjoint) S

end OpenConjectures.Geometry.ErdosProblem1071
