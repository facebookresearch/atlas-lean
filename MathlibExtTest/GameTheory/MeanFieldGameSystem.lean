/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MeanFieldGameSystem
public import MathlibExt.GameTheory.MeanFieldGameSystemUniqueness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory Set MathlibExt.Probability.FokkerPlanck
  MathlibExt.GameTheory.MeanFieldGameSystem

namespace MathlibExtTest.GameTheory.MeanFieldGameSystem

/-- The unique probability measure on the one-point space `ℝ⁰ = Fin 0 → ℝ`. -/
noncomputable def pt : ProbabilityMeasure (Fin 0 → ℝ) :=
  ⟨Measure.dirac 0, inferInstance⟩

private theorem volume_eq_dirac : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
  rw [Measure.volume_pi_eq_dirac]
  congr 1
  exact Subsingleton.elim _ _

private theorem norm_eq_zero' (x : Fin 0 → ℝ) : ‖x‖ = 0 := by
  rw [Subsingleton.elim x 0, norm_zero]

/-- Non-vacuity of `IsMFGClassicalSolution`, in the degenerate dimension `d = 0` (one state)
only: with `F = G = 0` and `m₀ = 1`, the pair `u = 0`, `m = 1` is a classical solution on
`[0, 1]`, its time and space derivatives being continuous. In this dimension the Lasry–Lions
monotonicity condition of the uniqueness theorem is vacuous, as there is only one probability
measure; a nondegenerate instance (a Gaussian convolution coupling `F(x, m) = (ρ * m)(x)`) needs
positive-definiteness of the Gaussian kernel and is not formalised. -/
private theorem isMFGClassicalSolution_const :
    IsMFGClassicalSolution (d := 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) 1
      (fun _ _ => 0) (fun _ _ => 1) (fun _ => pt) := by
  refine ⟨continuousOn_const, continuousOn_const, fun _ _ => ⟨contDiff_const, contDiff_const⟩,
    fun _ => ⟨contDiffOn_const, contDiffOn_const⟩,
    ⟨by simpa using continuousOn_const, by simpa using continuousOn_const,
      by simpa using continuousOn_const⟩,
    ⟨by simpa using continuousOn_const, by simpa using continuousOn_const,
      by simpa using continuousOn_const⟩,
    fun _ _ => ⟨fun _ => zero_le_one, ?_, ?_⟩, fun _ _ x => ?_, fun _ _ x => ?_, fun _ => rfl,
    fun _ => rfl⟩
  · simp [pt, volume_eq_dirac]
  · simp only [norm_eq_zero']
    exact integrable_zero _ _ _
  · simp [divergence]
  · simp [fokkerPlanckOp, divergence]

private theorem probabilityMeasure_eq (ν₁ ν₂ : ProbabilityMeasure (Fin 0 → ℝ)) : ν₁ = ν₂ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s -
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · simp [hs.eq_univ]

/-- The uniqueness theorem `isMFGClassicalSolution_unique` applied in dimension `d = 0`: with
`F = G = 0` and `m₀ = 1`, every classical solution on `[0, 1]` with bounded `u` is the constant
solution `u = 0`, `m = 1`. -/
example {u m : (Fin 0 → ℝ) → ℝ → ℝ} {μ : ℝ → ProbabilityMeasure (Fin 0 → ℝ)}
    (h : IsMFGClassicalSolution (d := 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1) 1 u m μ)
    (hb : ∃ B, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, |u x t| ≤ B) :
    ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, u x t = 0 ∧ m x t = 1 := by
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl, zero_le_one⟩)
  refine isMFGClassicalSolution_unique (d := 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1)
    one_pos 0 (by simp) (by simp) (by simp) (by simp) ?_ ?_ (by simp) h
    isMFGClassicalSolution_const ⟨B, fun x => ⟨hB x, fun t _ => by simp [norm_eq_zero', hB0]⟩⟩
    ⟨0, fun x => ⟨fun t _ => by simp, fun t _ => by simp [norm_eq_zero']⟩⟩
  · refine ⟨fun _ => zero_le_one, by simp [volume_eq_dirac], ⟨1, ⟨one_pos, le_rfl⟩, 0, ?_⟩, ?_⟩
    · simp
    · simp only [norm_eq_zero']
      simp
  · intro ν₁ ν₂ _ _ hne
    exact absurd (probabilityMeasure_eq ν₁ ν₂) hne

end MathlibExtTest.GameTheory.MeanFieldGameSystem
