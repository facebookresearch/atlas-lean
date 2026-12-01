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

/- Historical source status: partially_solved; source adequacy: source_faithful. -/




module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Topology.Instances.Nat

@[expose] public section

open Filter SimpleGraph

namespace OpenConjectures.Combinatorics.DenseOctahedronFreeIndependence



abbrev octahedron : SimpleGraph (Σ _ : Fin 3, Fin 2) :=
  completeMultipartiteGraph (fun _ : Fin 3 => Fin 2)

open scoped Classical in



noncomputable def conjecture : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ G : SimpleGraph (Fin n),
          octahedron.Free G →
          δ * (n : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) →
          c * (n : ℝ) ≤ (G.indepNum : ℝ)

end OpenConjectures.Combinatorics.DenseOctahedronFreeIndependence
