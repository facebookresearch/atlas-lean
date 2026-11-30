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
Copyright (c) 2026 Epoch AI
MIT License; original terms are retained in OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/-
Copyright 2026 The Formal Conjectures Authors.
Apache License, Version 2.0; original third-party terms are retained in
OpenConjectures/LICENSES/LeanOpenProblems.txt.
-/

/- # Complex structure on the 6-sphere (MO 1973) -/
module


public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Topology.Basic
@[expose] public section

open scoped Manifold

/-!
# Mathoverflow 1973

Does the 6-sphere $S^6$ admit the structure of a complex manifold?

*Reference:* [mathoverflow/1973](https://mathoverflow.net/questions/1973/)
asked by user [*Fetchinson0234*](https://mathoverflow.net/users/41312/victor-ramos)
-/

namespace OpenConjectures.Geometry.SixSphereComplexStructure

/-! Source record `LOP-SixSphereComplexStructure`, ported from LeanOpenProblems
(fc100open:Sources/Mathoverflow/1973.lean; isolated 1 file(s)) with theorem-to-def conversion only.
-/

/-- The unit `n`-sphere, defined as `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable abbrev unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.sphere 0 1

/--
Does the 6-sphere admit a complex structure, i.e. an atlas of holomorphically compatible charts
relating it to `EuclideanSpace ℂ (Fin 3)`?
-/
@[nolint defsWithUnderscore] -- Registered target name (metadata.json, README).
def mathoverflow_1973 : Prop := ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) (unitSphere 6),
      letI := atlas; IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 (unitSphere 6)

end OpenConjectures.Geometry.SixSphereComplexStructure
