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
Historical source status: open; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# The Poincaré conjecture
-/
module

public import Mathlib.Geometry.Manifold.PoincareConjecture
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

namespace OpenConjectures.Geometry.PoincareConjecture

universe u

/-! Source record `FC-PoincareConjecture`, ported from FormalConjectures
`Millennium/Poincare.lean`. The topological Poincaré conjecture is solved in
all dimensions, and the smooth classification is known outside dimension four.
The reusable predicates are Mathlib's
`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere` and
`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`; this module records
only the genuinely open smooth dimension-four target. Status: open. -/

/-- The four-dimensional smooth Poincaré conjecture is open. -/
@[nolint defsWithUnderscore] -- Preserve the existing API name, which other entries cite.
def poincare_smooth_dimension_four : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M],
    ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M 4

end OpenConjectures.Geometry.PoincareConjecture
