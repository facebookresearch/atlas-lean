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
# Erdős Problem 897
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

open Filter
open scoped Asymptotics Topology

namespace OpenConjectures.NumberTheory.ErdosProblem897

/-! Source record `FC-ErdosProblem897`, ported from FormalConjectures
`ErdosProblems/897.lean` and checked against erdosproblems.com/897.
The five claims are recorded as separately named declarations rather than
one conjunction: `differenceForm` and `quotientForm` are resolved false
(Wirsing 1981) and are kept for provenance only, with no Lean proof of the
counterexamples; `wirsingForm` is Wirsing's resolved-true characterization
(1970), stated without proof; `restrictedDifferenceForm` and
`restrictedQuotientForm` are the still-open variants. The quotient forms
carry an eventual-nonvanishing hypothesis on `f`, since the source
quotient is undefined where `f n = 0` while Lean division is total. -/

/-- Additivity on positive coprime arguments, as in the source. -/
def Additive (f : ℕ → ℝ) : Prop :=
  ∀ᵉ (a > 0) (b > 0), a.Coprime b → f (a * b) = f a + f b

/-- The prime-power ratio `f (p ^ k) / log (p ^ k)` is unbounded,
cofinally in the magnitude `p ^ k`. -/
def PrimePowerRatioUnbounded (f : ℕ → ℝ) : Prop :=
  ∀ (B : ℝ) (N : ℕ), ∃ p k : ℕ,
    p.Prime ∧ 0 < k ∧ N ≤ p ^ k ∧ B ≤ f (p ^ k) / Real.log (p ^ k)

/-- Unrestricted difference form. Resolved false (Wirsing 1981); recorded
for provenance, with no Lean proof of the negative resolution. -/
def differenceForm : Prop :=
  ∀ (f : ℕ → ℝ), Additive f → PrimePowerRatioUnbounded f →
    Filter.atTop.limsup (fun (n : ℕ) => ((f (n + 1) - f n) / (n : ℝ).log : EReal)) = ⊤

/-- Unrestricted quotient form. Resolved false (Wirsing 1981); recorded for
provenance, with no Lean proof of the negative resolution. -/
def quotientForm : Prop :=
  ∀ (f : ℕ → ℝ), Additive f → PrimePowerRatioUnbounded f →
    (∀ᶠ n in Filter.atTop, f n ≠ 0) →
    Filter.atTop.limsup (fun (n : ℕ) => ((f (n + 1) / f n : EReal))) = ⊤

/-- Wirsing's bounded-gap logarithmic characterization. Resolved true
(Wirsing 1970); the statement is recorded without a Lean proof. -/
def wirsingForm : Prop :=
  ∀ (f : ℕ → ℝ), Additive f →
    ∀ (C : ℝ), (∀ n, |f (n + 1) - f n| ≤ C) →
    ∃ c, ∃ (O : ℕ → ℝ), O =O[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n, f n = c * Real.log n + O n

/-- Difference form under the two prime-power laws. Open. -/
def restrictedDifferenceForm : Prop :=
  ∀ (f : ℕ → ℝ), Additive f → PrimePowerRatioUnbounded f →
    (∀ k p, 0 < k → p.Prime → f (p ^ k) = f p) ∨
      (∀ (k p : ℕ), 0 < k → p.Prime → f (p ^ k) = k * f p) →
    Filter.atTop.limsup (fun (n : ℕ) => ((f (n + 1) - f n) / (n : ℝ).log : EReal)) = ⊤

/-- Quotient form under the two prime-power laws. Open. -/
def restrictedQuotientForm : Prop :=
  ∀ (f : ℕ → ℝ), Additive f → PrimePowerRatioUnbounded f →
    (∀ k p, 0 < k → p.Prime → f (p ^ k) = f p) ∨
      (∀ (k p : ℕ), 0 < k → p.Prime → f (p ^ k) = k * f p) →
    (∀ᶠ n in Filter.atTop, f n ≠ 0) →
    Filter.atTop.limsup (fun (n : ℕ) => ((f (n + 1) / f n : EReal))) = ⊤

end OpenConjectures.NumberTheory.ErdosProblem897
