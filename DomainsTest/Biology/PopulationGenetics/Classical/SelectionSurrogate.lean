/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.SelectionSurrogate
import Mathlib.Tactic.Linarith

open Domains.Biology.SelectionSurrogate MeasureTheory WantedExt.Biology.GeneticVarianceWanted

-- A single mutation type of unit cost and effect saturates the dominance bound but
-- violates the corresponding uncorrected bound for the persistence-weighted input.
example :
    let m := Measure.dirac ((1, 1) : ℝ × ℝ)
    4 * ((1 : ℝ) / 2 * ∫ _ : ℝ × ℝ, (1 : ℝ) ^ 2 ∂m) <
      2 * (1 : ℝ) * ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m := by
  have hs : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hl : 1 < 1 / (1 - Real.exp (-1)) := by
    rw [lt_div_iff₀ hs]
    linarith [Real.exp_pos (-1)]
  simp only [integral_dirac, selectionCoefficient, one_pow, mul_one]
  linarith

-- Full dominance attains the factor four for any square-integrable trait law.
example (m : Measure (ℝ × ℝ)) (ν : ℝ) (hn : 0 ≤ ν)
    (hi : Integrable (fun p => p.2 ^ 2) m) :
    2 * ν * (∫ p, p.2 ^ 2 ∂m) = 4 * (ν / 2 * ∫ p, p.2 ^ 2 ∂m) := by
  apply le_antisymm (dominance_bound hn (a := Prod.snd) (d := fun _ => 1) hi (by simp))
  exact le_of_eq (by ring)

-- Combine the bounds without a separate second-moment hypothesis on the trait.
example {m : Measure (ℝ × ℝ)} {ν δ : ℝ} (hn : 0 < ν) (hx : ∀ᵐ p ∂m, 0 < p.1)
    (hd : ∀ᵐ p ∂m, p.1 ≤ δ)
    (hp : 0 < 2 * ν * ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m) :
    let A := 2 * ν * ∫ p, p.2 ^ 2 ∂m
    let V := 2 * ν * ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m
    1 < V / A ∧ V / A ≤ 1 + δ := by
  have hi : Integrable (fun p => p.1 * p.2 ^ 2 / selectionCoefficient p) m := by
    by_contra h
    rw [integral_undef h, mul_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨_, hA, hlt⟩ := strict_surrogate hn hx hp
  exact ⟨(lt_div_iff₀ hA).mpr (by simpa using hlt),
    (div_le_iff₀ hA).mpr (surrogate_upper hn.le hx hi hd).1⟩
