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
Historical source status: open; source adequacy: partial_scope.
These labels are retained from the source snapshot, not independently reverified.
-/

/-
# Erdős Problem 906
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Monotone.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Defs.Basic

@[expose] public section

namespace OpenConjectures.Analysis.ErdosProblem906

/-! Source record `FC-ErdosProblem906`, ported from FormalConjectures
`ErdosProblems/906.lean` (`theorem erdos_906`) and checked against
erdosproblems.com/906. -/

def conjecture : Prop :=
  ∃ f : ℂ → ℂ, (∀ p : Polynomial ℂ, f ≠ fun z => p.eval z) ∧ Differentiable ℂ f ∧
    ∀ n : ℕ → ℕ, StrictMono n →
      Dense { z | ∃ k, iteratedDeriv (n k) f z = 0 }

end OpenConjectures.Analysis.ErdosProblem906
