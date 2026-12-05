/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChainDynkin
import Mathlib.Tactic.NormNum

open scoped ENNReal
open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov (IsMarkovChain)
open MathlibExt.Probability.MarkovChainDynkin.IsMarkovChain (martingale_dynkin)

noncomputable section

-- Start in state `false`; the next state is always `true`.
private abbrev Ω := PUnit.{1}
private abbrev law : Measure Ω := Measure.dirac PUnit.unit
private def past : Filtration ℕ (inferInstance : MeasurableSpace Ω) := Filtration.const ℕ _ le_rfl
private def transition : Kernel Bool Bool := Kernel.deterministic (fun _ ↦ true) measurable_const
private local instance : IsMarkovKernel transition := by
  unfold transition
  infer_instance

private def jump : ℕ → Ω → Bool
  | 0, _ => false
  | _ + 1, _ => true

private def observable (b : Bool) : ℝ := if b then 1 else 0

private def compensated (n : ℕ) (ω : Ω) : ℝ :=
  observable (jump n ω) - observable (jump 0 ω) -
    ∑ k ∈ Finset.range n, ((∫ y, observable y ∂(transition (jump k ω))) - observable (jump k ω))

private theorem jump_isMarkovChain (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsMarkovChain jump past transition μ := by
  constructor
  · intro n
    exact measurable_const (a := jump n PUnit.unit)
  · intro n B hB
    change μ[(fun _ : Ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) true) | past n] =ᵐ[μ] _
    rw [condExp_of_stronglyMeasurable (past.le n) stronglyMeasurable_const (integrable_const _)]
    classical
    by_cases h : true ∈ B <;> simp [transition, Kernel.deterministic_apply', h]

private theorem observable_bounded : ∃ C : ℝ, ∀ b, ‖observable b‖ ≤ C :=
  ⟨1, fun b ↦ by cases b <;> simp [observable]⟩

example : Martingale compensated past law :=
  martingale_dynkin (jump_isMarkovChain law) (measurable_of_finite observable).stronglyMeasurable
    observable_bounded

-- The original statement includes finite measures that are not probability measures.
example : Martingale compensated past ((2 : ℝ≥0∞) • law) := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞) • law) := law.smul_finite (by norm_num)
  exact martingale_dynkin (jump_isMarkovChain _) (measurable_of_finite observable).stronglyMeasurable
    observable_bounded

example : Martingale compensated past 0 :=
  martingale_dynkin (jump_isMarkovChain 0) (measurable_of_finite observable).stronglyMeasurable
    observable_bounded

example : observable (jump 1 PUnit.unit) - observable (jump 0 PUnit.unit) = 1 := by
  norm_num [jump, observable]

example : (∫ y, observable y ∂(transition (jump 0 PUnit.unit))) -
    observable (jump 0 PUnit.unit) = 1 := by
  norm_num [transition, Kernel.deterministic_apply, integral_dirac, jump, observable]

example : compensated 1 PUnit.unit - compensated 0 PUnit.unit = 0 := by
  norm_num [compensated, transition, Kernel.deterministic_apply, integral_dirac, jump, observable]
