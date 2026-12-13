/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Metrizable.TwoSheetDiagonal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

open RelativeDiagonal Topology TopologicalSpace Set Function unitInterval
open scoped OnePoint

namespace RelativeDiagonalTest

variable {D : Type*} [TopologicalSpace D] [DiscreteTopology D]

local notation "π" => OnePoint.map (Prod.fst : D × Bool → D)

-- Every ordinary fiber has exactly the two displayed points; the last fiber has just infinity.
example : (∀ d : D, π ⁻¹' {OnePoint.some d} = {OnePoint.some (d,false), OnePoint.some (d,true)}) ∧
    π ⁻¹' {(∞ : OnePoint D)} = {∞} := by
  constructor
  · intro d; ext z; induction z using OnePoint.rec with
    | infty => simp
    | coe z => obtain ⟨e, b⟩ := z; cases b <;> simp
  · ext z; induction z using OnePoint.rec <;> simp

-- Thus even finite fibers need not admit one global sequence of separating coordinates.
example [Uncountable D] : ¬ ∃ g : C(OnePoint (D × Bool), ℕ → I),
    IsClosedEmbedding (fun x ↦ (π x, g x)) := by
  obtain ⟨hc, he⟩ := two_sheet_criterion D
  exact fun h ↦ not_countable (α := D) (he.mp ((embedding_iff hc).mpr h))

-- A countable set of base labels does work, with the very same point-fiber formulas.
example : ∃ g : C(OnePoint (ℕ × Bool), ℕ → I),
    IsClosedEmbedding (fun x ↦ (OnePoint.map (Prod.fst : ℕ × Bool → ℕ) x, g x)) := by
  obtain ⟨hc, he⟩ := two_sheet_criterion ℕ
  exact (embedding_iff hc).mp (he.mpr inferInstance)

-- The ambient square here has no Gδ diagonal, but the projection of its product with an
-- interval does have a relative Gδ diagonal. No metrizable-base assumption may be inferred.
example : let _ : TopologicalSpace (ULift.{0} ℝ) := ⊥
    let Y := OnePoint (ULift.{0} ℝ × Bool)
    ¬ MetrizableSpace Y ∧
      IsGδ {p : {p : (Y × I) × (Y × I) // p.1.1 = p.2.1} | p.val.1 = p.val.2} := by
  let _ : TopologicalSpace (ULift.{0} ℝ) := ⊥
  let _ : DiscreteTopology (ULift.{0} ℝ) := ⟨rfl⟩
  let Y := OnePoint (ULift.{0} ℝ × Bool)
  constructor
  · intro h
    obtain ⟨_, he⟩ := two_sheet_criterion (ULift.{0} ℝ)
    have hd := (sneider (X := Y)).mpr h
    exact not_countable (α := ULift.{0} ℝ) (he.mp (IsGδ.preimage continuous_subtype_val hd))
  · apply (embedding_iff (f := (Prod.fst : Y × I → Y)) continuous_fst).mpr
    let g : C(Y × I, ℕ → I) := ⟨fun z _ ↦ z.2, continuous_pi fun _ ↦ continuous_snd⟩
    refine ⟨g, (continuous_fst.prodMk g.continuous).isClosedEmbedding ?_⟩
    intro a b h
    have h₁ : a.1 = b.1 := congrArg (fun z : Y × (ℕ → I) ↦ z.1) h
    have h₂ : a.2 = b.2 := congrArg (fun z : Y × (ℕ → I) ↦ z.2 0) h
    exact Prod.ext h₁ h₂

end RelativeDiagonalTest
