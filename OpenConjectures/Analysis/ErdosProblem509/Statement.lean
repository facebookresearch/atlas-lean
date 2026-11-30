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
# Erdős Problem 509
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

open Polynomial

namespace OpenConjectures.Analysis.ErdosProblem509

universe u v

variable {M : Type u} [MetricSpace M]

/-- An `r`-bounded disc cover of a subset of a metric space `M` is an indexed
family of closed discs whose radii sum to at most `r`. Verbatim from FC's
`ErdosProblems/509.lean`. -/
structure BoundedDiscCover (S : Set M) (r : ℝ) (ι : Type v) where
  /-- The center of each disc. -/
  (C : ι → M)
  /-- The radius of each disc. -/
  (R : ι → ℝ)
  (h_cover : S ⊆ ⋃ (i : ι), Metric.closedBall (C i) (R i))
  (h_summable : Summable (fun i : ι => R i))
  (h_bdd : ∑' i, R i ≤ r)
  (h_pos : ∀ i, 0 < R i)

/-! Source record `FC-ErdosProblem509`, ported from FormalConjectures
`ErdosProblems/509.lean` and checked against erdosproblems.com/509. The
`BoundedDiscCover` structure is inlined entry-local, verbatim; the API lemma
and the empty-cover construction are omitted (proofs live upstream). Each
`answer(...)` wrapper is elaborated to the stated side. Status: open (radius
`2`). The known Cartan and Pommerenke bounds are documented as external
results in the registry rather than as open statement targets. -/

/-- Can `{z : |f(z)| ≤ 1}` be covered by discs of total radius `≤ 2`? -/
def conjecture : Prop :=
  ∀ (f : ℂ[X]), f.Monic → f.natDegree ≠ 0 →
    ∃ (ι : Type), Nonempty (BoundedDiscCover {z | ‖f.eval z‖ ≤ 1} 2 ι)

end OpenConjectures.Analysis.ErdosProblem509
