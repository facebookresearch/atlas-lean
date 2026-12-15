/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly.ApproximateReconstruction
public import Mathlib.Tactic.NormNum

/-!
# Tests for approximate reconstruction from corrupted reads

Instances of both parts of the approximate reconstruction theorem: part (1) for the binary
alphabet `Bool`, and part (2) for the four-letter alphabet `Fin 4` with approximation factor `4`,
which gives a positive error-rate threshold below which long enough and numerous enough reads
allow reconstruction within edit distance `4 ε n`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.CorruptedReadAssembly.ApproximateReconstruction

open Domains.Biology.ComputationalBiology.CorruptedReadAssembly Filter
open WantedExt.Biology.ComputationalBiology.CorruptedReadAssemblyWanted

-- Part (1) for the binary alphabet: one approximation factor serves every error rate.
example : ∃ C Cbar : ℝ, ∀ ε : ℝ, 0 < ε → ∀ Lbar : ℝ, Cbar / ε < Lbar → ∀ δ : ℝ, 0 < δ →
    ∀ N : ℕ → ℕ, (∀ᶠ n in atTop, (coverageNumber n (readLength Lbar n) δ : ℝ) / ε < N n) →
    ∃ A, IsApproxReconstruction Bool (readLength Lbar) N ε C δ A := by
  obtain ⟨C, Cbar, h⟩ := approximateReconstruction.{0}.1
  exact ⟨C (Fintype.card Bool), Cbar (Fintype.card Bool), fun ε hε Lbar hL δ hδ N hN =>
    h Bool ε hε Lbar hL δ hδ N hN⟩

-- Part (2) for the four-letter alphabet and approximation factor `4`: a positive error-rate
-- threshold below which long enough reads and enough of them allow reconstruction within
-- edit distance `4 ε n`.
example : ∃ Cbar ε₀ C' : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Lbar : ℝ, Cbar / ε ≤ Lbar →
    ∀ δ : ℝ, 0 < δ → ∀ N : ℕ → ℕ,
    (∀ᶠ n in atTop, C' * (coverageNumber n (readLength Lbar n) δ : ℝ) / ε ≤ N n) →
    ∃ A, IsApproxReconstruction (Fin 4) (readLength Lbar) N ε 4 δ A := by
  obtain ⟨Cbar, h⟩ := approximateReconstruction.{0}.2
  obtain ⟨ε₀, C', h'⟩ := h 4 (by norm_num)
  obtain ⟨hpos, hrec⟩ := h' (Fin 4)
  exact ⟨Cbar (Fintype.card (Fin 4)), ε₀ (Fintype.card (Fin 4)), C' (Fintype.card (Fin 4)), hpos,
    hrec⟩

end DomainsTest.Biology.ComputationalBiology.CorruptedReadAssembly.ApproximateReconstruction
