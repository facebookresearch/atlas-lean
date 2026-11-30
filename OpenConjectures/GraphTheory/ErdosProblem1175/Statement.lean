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
# Erdős Problem 1175
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import MathlibExt.Combinatorics.SimpleGraph.Coloring.Vertex

@[expose] public section

open Cardinal SimpleGraph

namespace OpenConjectures.GraphTheory.ErdosProblem1175

/-! Source record `FC-ErdosProblem1175`, ported from FormalConjectures
`ErdosProblems/1175.lean` (`theorem erdos_1175`, its consistency and
threshold variants, and the two test theorems) and checked against
erdosproblems.com/1175. `SimpleGraph.chromaticCardinal` is reused from
MathlibExt; `CliqueFree` and `cliqueFree_bot` are Mathlib's. The main
question and the threshold form are the conjectural targets `mainQuestion` and
`thresholdForm`. Shelah's consistency of a negative answer at
`κ = λ = ℵ₁` is metamathematics, recorded in the registry sources only.
Status: listed as open at erdosproblems.com; the current status is unknown (not independently reverified; reviewed 2026-10-05). -/

/-- Graphs of chromatic number `μ` contain triangle-free subgraphs of chromatic `κ`. -/
def mainQuestion : Prop :=
  ∀ (κ : Cardinal), ℵ₀ < κ →
    ∃ (μ : Cardinal),
      ∀ (V : Type*) (G : SimpleGraph V), G.chromaticCardinal = μ →
        ∃ (H : G.Subgraph), H.coe.CliqueFree 3 ∧ H.coe.chromaticCardinal = κ

/-- The threshold form: chromatic number at least `μ` suffices. -/
def thresholdForm : Prop :=
  ∀ (κ : Cardinal), ℵ₀ < κ →
    ∃ (μ : Cardinal),
      ∀ (V : Type*) (G : SimpleGraph V), μ ≤ G.chromaticCardinal →
        ∃ (H : G.Subgraph), H.coe.CliqueFree 3 ∧ H.coe.chromaticCardinal = κ

/-- Every graph has a triangle-free subgraph (the empty one). -/
theorem exists_triangle_free_subgraph
    (V : Type*) (G : SimpleGraph V) : ∃ H : G.Subgraph, H.coe.CliqueFree 3 :=
  ⟨⊥, by simp [SimpleGraph.cliqueFree_bot (by norm_num : 2 ≤ 3)]⟩

/-- The threshold form implies the exact form. -/
theorem threshold_implies_exact :
    (∀ (κ : Cardinal.{0}), ℵ₀ < κ →
      ∃ (μ : Cardinal.{0}),
        ∀ (V : Type) (G : SimpleGraph V), μ ≤ G.chromaticCardinal →
          ∃ (H : G.Subgraph), H.coe.CliqueFree 3 ∧ H.coe.chromaticCardinal = κ) →
    (∀ (κ : Cardinal.{0}), ℵ₀ < κ →
      ∃ (μ : Cardinal.{0}),
        ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = μ →
          ∃ (H : G.Subgraph), H.coe.CliqueFree 3 ∧ H.coe.chromaticCardinal = κ) := by
  intro h κ hκ
  obtain ⟨μ, hμ⟩ := h κ hκ
  exact ⟨μ, fun V G hG => hμ V G hG.ge⟩

end OpenConjectures.GraphTheory.ErdosProblem1175
