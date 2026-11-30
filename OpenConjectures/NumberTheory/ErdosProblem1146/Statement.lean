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
# Erdős Problem 1146
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.Schnirelmann
public import Mathlib.Basic.Real.Basic

@[expose] public section

open scoped Pointwise

namespace OpenConjectures.NumberTheory.ErdosProblem1146

/-! Source record `FC-ErdosProblem1146`, ported from FormalConjectures
`ErdosProblems/1146.lean` (`theorem erdos_1146`) and checked against
erdosproblems.com/1146. `schnirelmannDensity` is Mathlib's. The
source answer wrapper is dropped. Status: open. -/

/-- `A ⊆ ℕ` is an essential component for Schnirelmann density. -/
def IsEssentialComponent (A : Set ℕ) : Prop :=
  open scoped Classical in
  ∀ B : Set ℕ,
    let b := schnirelmannDensity B
    0 < b → b < 1 → schnirelmannDensity ((A ∪ {0}) + (B ∪ {0})) > b

/-- Is `{2^m·3^n}` an essential component? -/
def conjecture : Prop :=
  IsEssentialComponent { k | ∃ m n : ℕ, k = 2 ^ m * 3 ^ n }

end OpenConjectures.NumberTheory.ErdosProblem1146
