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
# Erdős Problem 1167
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

universe u

namespace OpenConjectures.Combinatorics.ErdosProblem1167

open Cardinal Ordinal

/-! Source record `FC-ErdosProblem1167`, ported from FormalConjectures
`ErdosProblems/1167.lean` (`theorem erdos_1167`, its four variants, and
the three proved lemmas) and checked against erdosproblems.com/1167. The
partition relation is entry-local. The main stepping-down claim and the
binary, infinite-bounded, and `r = 2` variants are conjectural targets; the
finite-targets variant established in [EHMR84] is the unregistered
companion `finiteVariant`. The one-color reduction and the two
sharpness counterexamples are proved in `Results/Counterexamples`.
Status: listed as open at erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- The multicolor `r`-uniform cardinal partition relation
`μ → (ν_α)_{α<γ}^r` (entry-local). -/
def cardinalPartitionRel (μ : Cardinal.{u}) (r : ℕ) (γ : Ordinal.{u})
    (ν : γ.ToType → Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = μ →
    ∀ col : {s : Finset A // s.card = r} → γ.ToType,
      ∃ (i : γ.ToType) (H : Set A),
        #H = ν i ∧
        ∀ (s : Finset A) (hs : s.card = r), (↑s : Set A) ⊆ H → col ⟨s, hs⟩ = i

/-- Stepping-down for Erdős–Hajnal–Rado partition relations (conjectural). -/
def steppingDown : Prop :=
  ∀ (r : ℕ), 2 ≤ r →
    ∀ (lam : Cardinal.{u}), ℵ₀ ≤ lam →
    ∀ (γ : Ordinal.{u}), 2 ≤ γ →
    ∀ (κ : γ.ToType → Cardinal.{u}),
      cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ (fun α => κ α + 1) →
      cardinalPartitionRel lam r γ κ

/-- The finite-targets variant (established in [EHMR84]; companion). -/
def finiteVariant : Prop :=
  ∀ (r : ℕ) (_hr : 2 ≤ r) (lam : Cardinal.{u}) (_hlam : ℵ₀ ≤ lam)
    (γ : Ordinal.{u}) (_hγ : 2 ≤ γ) (n : γ.ToType → ℕ),
    cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ
        (fun α => (n α : Cardinal.{u}) + 1) →
    cardinalPartitionRel lam r γ (fun α => (n α : Cardinal.{u}))

/-- The two-colour stepping-down variant (conjectural). -/
def binaryStepping : Prop :=
  ∀ (r : ℕ) (_hr : 2 ≤ r) (lam : Cardinal.{u}) (_hlam : ℵ₀ ≤ lam)
    (κ : (2 : Ordinal.{u}).ToType → Cardinal.{u})
    (_hκ : ∀ α, (r : Cardinal.{u}) < κ α),
    cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) 2 (fun α => κ α + 1) →
    cardinalPartitionRel lam r 2 κ

/-- The infinite bounded-targets variant (conjectural). -/
def infiniteBounded : Prop :=
  ∀ (r : ℕ) (_hr : 2 ≤ r) (lam : Cardinal.{u}) (_hlam : ℵ₀ ≤ lam)
    (γ : Ordinal.{u}) (_hγ : 2 ≤ γ) (κ : γ.ToType → Cardinal.{u})
    (_hκ : ∀ i, ℵ₀ ≤ κ i) (_hκ_le : ∀ i, κ i ≤ lam),
    cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) (r + 1) γ κ →
    cardinalPartitionRel lam r γ κ

/-- The `r = 2` stepping-down variant (conjectural). -/
def twoToThree : Prop :=
  ∀ (lam : Cardinal.{u}) (_hlam : ℵ₀ ≤ lam)
    (γ : Ordinal.{u}) (_hγ : 2 ≤ γ) (κ : γ.ToType → Cardinal.{u})
    (_hκ : ∀ α, (2 : Cardinal.{u}) < κ α),
    cardinalPartitionRel ((2 : Cardinal.{u}) ^ lam) 3 γ (fun α => κ α + 1) →
    cardinalPartitionRel lam 2 γ κ

end OpenConjectures.Combinatorics.ErdosProblem1167
