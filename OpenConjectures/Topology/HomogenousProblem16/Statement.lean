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
Material declarations are traced to the immutable upstream files in
provenance/open-conjectures.json. ATLAS adds notices, omits non-license source
prose, and rewrites recorded adapter imports. Mathematical declarations are
unchanged. Historical source labels are retained, not independently reverified.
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

/- Historical source status: open; source adequacy: source_faithful. -/




module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import MathlibExt.Topology.CountablyMonolithic
public import MathlibExt.Topology.HomogeneousSpace

@[expose] public section

namespace OpenConjectures.Topology.HomogenousProblem16

open scoped Cardinal



def problem16 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], T2Space X → CompactSpace X →
    HomogeneousSpace X → CountablyMonolithicSpace X → #X ≤ 𝔠

end OpenConjectures.Topology.HomogenousProblem16
