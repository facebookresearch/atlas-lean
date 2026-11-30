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
# Erdős Problem 881
-/
module

public import MathlibExt.Combinatorics.Additive.Basis
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Filter.Basic

@[expose] public section

namespace OpenConjectures.NumberTheory.ErdosProblem881

/-! Source record `FC-ErdosProblem881`, ported from FormalConjectures
`ErdosProblems/881.lean` (`theorem erdos_881`) and checked against
erdosproblems.com/881. `IsAsymptoticAddBasisOfOrder` is MathlibExt's (ported
from FC's `FormalConjecturesForMathlib`, additive version written directly).
The `answer` placeholder wrapper is dropped. Status: open. -/

/-- Minimal asymptotic additive basis: removing any infinite set kills the basis. -/
def IsMinimalAsymptoticAddBasisOfOrder (k : ℕ) (A : Set ℕ) : Prop :=
  A.IsAsymptoticAddBasisOfOrder k ∧
    ∀ ⦃B : Set ℕ⦄, B ⊆ A → B.Infinite → ¬ (A \ B).IsAsymptoticAddBasisOfOrder k

/-- Minimal order-`k` bases step up to order `k+1` after deleting some infinite set. -/
def conjecture : Prop :=
  ∀ (k : ℕ) (A : Set ℕ),
    IsMinimalAsymptoticAddBasisOfOrder k A →
      ∃ (B : Set ℕ), B ⊆ A ∧ B.Infinite ∧
        (A \ B).IsAsymptoticAddBasisOfOrder (k + 1)

end OpenConjectures.NumberTheory.ErdosProblem881
