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
# Erdős Problem 337
-/
module

public import MathlibExt.Combinatorics.Additive.Basis
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Filter Set Asymptotics
open scoped Pointwise

namespace OpenConjectures.NumberTheory.ErdosProblem337

/-! Source record `FC-ErdosProblem337`, ported from FormalConjectures
`ErdosProblems/337.lean` (`theorem erdos_337` and its `h_fold` and
`ruzsa_turjanyi` variants) and checked against erdosproblems.com/337.
`IsAsymptoticAddBasis` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`, additive version written directly).
Status: open for the `2N`-normalized variant. The historical form and its
Ruzsa–Turjányi generalization are documented as known refutations, not
re-encoded as unproved declarations in this statement module. -/

/-- The still-open `2N`-normalized sumset variant. -/
def normalizedVariant : Prop :=
  ∀ A : Set ℕ, A.IsAsymptoticAddBasis →
    (fun N : ℕ ↦ ((A ∩ Icc 1 N).ncard : ℝ)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) →
    Tendsto (fun N : ℕ ↦
        (((A + A) ∩ Icc 1 (2 * N)).ncard : ℝ) / ((A ∩ Icc 1 N).ncard : ℝ))
      atTop atTop

end OpenConjectures.NumberTheory.ErdosProblem337
