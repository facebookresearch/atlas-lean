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
# Erdős Problem 1119
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section

open Cardinal Order
open scoped Cardinal

namespace OpenConjectures.Analysis.ErdosProblem1119

/-! Source record `FC-ErdosProblem1119`, ported from FormalConjectures
`ErdosProblems/1119.lean` (`theorem erdos_1119`,
`erdos_1119.variants.easy_case`, `erdos_wetzel`, `erdos_wetzel_ch`,
`erdos_1119.test.empty_family`) and checked against erdosproblems.com/1119.
The actual source question is the target `mainQuestion` (independent of
ZFC); the settled easy/Wetzel/CH claims and the empty-family check are
unregistered companions. Status: independent of ZFC (Kumar–Shelah
[KuSh17] vs Schilhan–Weinert [ScWe24]). -/

/-- Families of entire functions with bounded pointwise values have
bounded size (independent of ZFC). -/
def mainQuestion : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → m < 𝔠 →
    ∀ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) →
      (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) →
      #F ≤ m

/-- The easy case `m⁺ < 𝔠` (settled companion). -/
def easyCase : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m → succ m < 𝔠 → ∀ F : Set (ℂ → ℂ),
    (∀ f ∈ F, Differentiable ℂ f) →
    (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ F, f z₀ = y} ≤ m) → #F ≤ m

/-- Wetzel's theorem (settled companion). -/
def wetzelTheorem : Prop :=
  ∀ (_ : (ℵ_ 1 : Cardinal.{0}) < (𝔠 : Cardinal.{0})) (F : Set (ℂ → ℂ)),
    (∀ f ∈ F, Differentiable ℂ f) →
    (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) →
    F.Countable

/-- Wetzel sharpness under CH (settled companion). -/
def wetzelSharpUnderCH : Prop :=
  ∀ _ : (𝔠 : Cardinal.{0}) = (ℵ_ 1 : Cardinal.{0}),
    ∃ F : Set (ℂ → ℂ), (∀ f ∈ F, Differentiable ℂ f) ∧
      (∀ z₀ : ℂ, {y : ℂ | ∃ f ∈ F, f z₀ = y}.Countable) ∧
      ¬ F.Countable

/-- The empty family satisfies the bounds (trivial companion). -/
def emptyFamilyCheck : Prop :=
  ∀ (m : Cardinal.{0}), ℵ₀ < m →
    (∀ f ∈ (∅ : Set (ℂ → ℂ)), Differentiable ℂ f) ∧
    (∀ z₀ : ℂ, #{y : ℂ | ∃ f ∈ (∅ : Set (ℂ → ℂ)), f z₀ = y} ≤ m) ∧
    #(∅ : Set (ℂ → ℂ)) ≤ m

end OpenConjectures.Analysis.ErdosProblem1119
