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
# Erdős Problem 868
-/
module

public import MathlibExt.Combinatorics.Additive.Basis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Filter Real

namespace OpenConjectures.NumberTheory.ErdosProblem868

/-! Source record `FC-ErdosProblem868`, ported from FormalConjectures
`ErdosProblems/868.lean` (`theorem erdos_868.parts.i-ii` and the `fixed_ε`
and `Hartter_Nathanson` variants) and checked against erdosproblems.com/868.
`IsAsymptoticAddBasisOfOrder` is MathlibExt's (ported from FC's
`FormalConjecturesForMathlib`, additive version written directly).
Status: mixed (Larsen and Larsen [LaLa26] refuted both parts;
Erdős–Nathanson and Härtter–Nathanson proved the variants as stated). -/

/-- Representation count of `n` as a sum of `o` elements of `A`. -/
@[nolint defsWithUnderscore]
noncomputable def ncard_add_repr (A : Set ℕ) (o : ℕ) (n : ℕ) : ℕ :=
  { a : Fin o → ℕ | Set.range a ⊆ A ∧ ∑ i, a i = n }.ncard

/-- Minimal sub-bases exist under divergent representation counts
(part I, disproved). -/
def partI : Prop :=
  ∀ (A : Set ℕ), A.IsAsymptoticAddBasisOfOrder 2 →
    Tendsto (fun n => ncard_add_repr A 2 n) atTop atTop → ∃ B ⊆ A,
    B.IsAsymptoticAddBasisOfOrder 2 ∧ ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2

/-- Minimal sub-bases exist under `ε log n` representation growth
(part II, disproved). -/
def partII : Prop :=
  ∀ᵉ (A : Set ℕ) (ε > 0), A.IsAsymptoticAddBasisOfOrder 2 →
    (∀ᶠ (n : ℕ) in atTop, ε * log n < ncard_add_repr A 2 n) → ∃ B ⊆ A,
    B.IsAsymptoticAddBasisOfOrder 2 ∧ ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2

/-- Both parts are false (companion recording the disproofs). -/
def disprovedParts : Prop := ¬ partI ∧ ¬ partII

/-- The Erdős–Nathanson logarithmic variant (established). -/
def erdosNathansonVariant : Prop :=
  ∀ (A : Set ℕ), A.IsAsymptoticAddBasisOfOrder 2 →
    (∀ᶠ (n : ℕ) in atTop, (log (4 / 3))⁻¹ * log n < ncard_add_repr A 2 n) → ∃ B ⊆ A,
    B.IsAsymptoticAddBasisOfOrder 2 ∧ ∀ b ∈ B, ¬(B \ {b}).IsAsymptoticAddBasisOfOrder 2

/-- The Härtter–Nathanson higher-order variant (established). -/
def hartterNathansonVariant : Prop :=
  ∀ (o : ℕ) (_ : 1 < o), ∃ (A : Set ℕ),
    A.IsAsymptoticAddBasisOfOrder o ∧ ∀ B ⊆ A, B.IsAsymptoticAddBasisOfOrder o →
    ∃ b ∈ B, (B \ {b}).IsAsymptoticAddBasisOfOrder o

end OpenConjectures.NumberTheory.ErdosProblem868
