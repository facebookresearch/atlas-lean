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
Copyright 2025 The Formal Conjectures Authors.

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
Historical source status: resolved_false; source adequacy: source_faithful.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 846
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MathlibExt.Geometry.TwoD

@[expose] public section

namespace OpenConjectures.Geometry.ErdosProblem846

/-! Source record `FC-ErdosProblem846`, ported from FormalConjectures
`ErdosProblems/846.lean` and checked against erdosproblems.com/846.
`Set.Triplewise` and `EuclideanGeometry.NonTrilinear` are reused from
`Atlas.MathlibExt.Geometry.TwoD`; the plane is `EuclideanSpace ℝ (Fin 2)`.
The source proposition is preserved; its external disproof and a pinned
external Lean counterexample proof are recorded in the registry. This module
states the proposition but does not prove or refute it. -/

/-- Every `B ⊆ A` holds a large non-trilinear subset. -/
def NonTrilinearFor (A : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) : Prop :=
  ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), ↑B ⊆ A → ∃ C ⊆ B,
    ε * B.card ≤ C.card ∧ EuclideanGeometry.NonTrilinear (C : Set (EuclideanSpace ℝ (Fin 2)))

/-- `A` is a finite union of non-trilinear sets. -/
def WeaklyNonTrilinear (A : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ B : Finset (Set (EuclideanSpace ℝ (Fin 2))), A = sSup B ∧
    ∀ b ∈ B, EuclideanGeometry.NonTrilinear b

/-- Every infinite planar set whose finite subsets contain uniformly large
non-trilinear subsets is a finite union of non-trilinear sets. -/
def conjecture : Prop :=
  ∀ᵉ (A : Set (EuclideanSpace ℝ (Fin 2))) (ε > 0),
    A.Infinite → NonTrilinearFor A ε → WeaklyNonTrilinear A

end OpenConjectures.Geometry.ErdosProblem846
