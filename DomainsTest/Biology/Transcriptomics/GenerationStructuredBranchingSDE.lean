/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDE

open WantedExt.Biology.GenerationStructuredBranchingSDEWanted

-- Cells are binary ancestry paths, with the most recent daughter index first.
example : Cell = List Bool :=
  rfl

-- Gene-expression states are points of a Euclidean space.
example (g : ℕ) : State g = EuclideanSpace ℝ (Fin g) :=
  rfl

open scoped ENNReal NNReal

-- The driving family sends `inl ()` to the initial state, and a cell's indices `false` and `true`
-- to its clock and its mark.
example {g : ℕ} {Ω : Type*} (D : Drivers g Ω) (a : Cell) (ω : Ω) :
    driverFamily D (Sum.inl ()) ω = Sum.inr (Sum.inr (D.initial ω)) ∧
      driverFamily D (Sum.inr (a, Sum.inr false)) ω = Sum.inr (Sum.inl (D.clock a ω)) ∧
      driverFamily D (Sum.inr (a, Sum.inr true)) ω = Sum.inr (Sum.inl (D.mark a ω)) :=
  ⟨rfl, rfl, rfl⟩

-- A cell is alive from its birth time, included, until its division or death, excluded.
example {g : ℕ} {Ω : Type*} (G : Genealogy g Ω) (t : ℝ≥0) (ω : Ω) (a : Cell) :
    Alive G t ω a ↔
      G.birth a ω ≤ (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < G.birth a ω + G.lifetime a ω :=
  Iff.rfl

-- Negative generations have zero intensity.
example {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (G : Genealogy g Ω) (t : ℝ≥0) : intensity P G t (-1) = 0 := by
  simp [intensity]
