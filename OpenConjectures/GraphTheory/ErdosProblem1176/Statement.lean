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
# Erdős Problem 1176
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Ordinal.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

open Cardinal

namespace OpenConjectures.GraphTheory.ErdosProblem1176

/-! Source record `FC-ErdosProblem1176`, ported from FormalConjectures
`ErdosProblems/1176.lean` (`theorem erdos_1176`) and checked against
erdosproblems.com/1176. `SimpleGraph.chromaticCardinal` is reused from
MathlibExt; `G.edgeSet`, `G.Adj`, and `Sym2` are Mathlib's. The
source answer wrapper is dropped. Status: listed as open at erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- Edge colourings with `ℵ₁` colours capturing all countable vertex colourings. -/
def conjecture : Prop :=
  ∀ {V : Type*} (G : SimpleGraph V), G.chromaticCardinal = aleph 1 →
    ∃ (EColor : Type) (_ : mk EColor = aleph 1) (c_edge : G.edgeSet → EColor),
      ∀ (VColor : Type) (_ : mk VColor ≤ aleph 0) (c_vert : V → VColor),
        ∃ (vc : VColor),
          ∀ (ec : EColor), ∃ (u v : V) (h : G.Adj u v),
            c_vert u = vc ∧ c_vert v = vc ∧ c_edge ⟨s(u, v), h⟩ = ec

end OpenConjectures.GraphTheory.ErdosProblem1176
