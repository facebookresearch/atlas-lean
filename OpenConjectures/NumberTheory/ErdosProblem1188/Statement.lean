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
# Erdős Problem 1188
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import MathlibExt.NumberTheory.CoveringSystem

@[expose] public section

open Filter

open scoped Topology

namespace OpenConjectures.NumberTheory.ErdosProblem1188

/-! Source record `FC-ErdosProblem1188`, ported from FormalConjectures
`ErdosProblems/1188.lean` (`theorem erdos_1188`) and checked against
erdosproblems.com/1188. The FC theorem is stated without an `answer`
wrapper; FC marks it solved via an external Lean proof. Status: open on
erdosproblems.com/1188; this exact asymptotic is an unrefereed AI-assisted
claim, recorded in the entry metadata. -/

/-- A congruence class `a mod n`. -/
abbrev CongruenceClass := ℕ × ℕ

/-- Valid classes have modulus at least 2. -/
def ValidClass (c : CongruenceClass) : Prop := 2 ≤ c.1 ∧ c.2 < c.1

/-- The classes cover all integers. -/
def Covers (S : Finset CongruenceClass) : Prop :=
  Int.IsCoveringSystem (S.image fun c => ((c.2 : ℤ), c.1))

/-- The classes have pairwise distinct moduli. -/
def HasDistinctModuli (S : Finset CongruenceClass) : Prop :=
  ∀ ⦃c₁⦄, c₁ ∈ S → ∀ ⦃c₂⦄, c₂ ∈ S → c₁.1 = c₂.1 → c₁ = c₂

/-- Minimal distinct covering systems. -/
def IsMinimalDistinctCoveringSystem (S : Finset CongruenceClass) : Prop :=
  (∀ c ∈ S, ValidClass c) ∧ HasDistinctModuli S ∧ Covers S ∧
    ∀ T : Finset CongruenceClass, T ⊂ S → ¬ Covers T

/-- All classes with moduli in `[2, x]`. -/
def ClassesUpTo (x : ℕ) : Finset CongruenceClass :=
  (Finset.Icc 2 x).biUnion fun n => (Finset.range n).image fun a => (n, a)

open scoped Classical in
/-- The count of minimal distinct covering systems with moduli in `[1, x]`. -/
noncomputable def coveringCount (x : ℕ) : ℕ :=
  ((ClassesUpTo x).powerset.filter IsMinimalDistinctCoveringSystem).card

/-- `log log F(x) / log x → 1`. -/
def conjecture : Prop :=
  Tendsto (fun x : ℕ => Real.log (Real.log (coveringCount x : ℝ)) / Real.log (x : ℝ))
    atTop (𝓝 1)

end OpenConjectures.NumberTheory.ErdosProblem1188
