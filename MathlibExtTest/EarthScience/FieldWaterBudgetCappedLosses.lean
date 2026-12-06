/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.EarthScience.FieldWaterBudgetCappedLosses
import Mathlib.Tactic.NormNum

/-!
# Tests for the field water budget with capped losses

Constant positive inputs and loss caps, positive time constants and drainage coefficient,
and positive field capacity exercise both caps, depth-limited losses, inactive and active
drainage, negative and positive initial depths, forward uniqueness, nonnegativity and
volume scaling. A solution starting above field capacity shows there is no capacity bound.

Sources: R. G. Allen, L. S. Pereira, D. Raes and M. Smith, *Crop Evapotranspiration*, FAO
Irrigation and Drainage Paper 56, 1998, Chapter 8, the soil water stress coefficient
(Equations 80-81) and the root-zone water balance (Equations 85 and 88),
`https://www.fao.org/3/x0490e/x0490e0e.htm`; the model here is adapted from it.
G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
Mathematics 140, American Mathematical Society, 2012, Theorem 1.3 (§1.5), Theorem 2.2 (§2.2)
and Corollary 2.6 (§2.3).
-/

namespace MathlibExtTest.EarthScience.FieldWaterBudgetCappedLosses

private noncomputable def field (_t s : ℝ) : ℝ :=
  3 + 2 - min 2 (max s 0 / 2) - min 3 (max s 0 / 3) - 1 * max (s - 4) 0

private def IsSol (S : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt S (field t (S t)) t

private theorem budget :
    (∀ _t : ℝ, min (2 : ℝ) (max 0 0 / 2) = 0 ∧ min (3 : ℝ) (max 0 0 / 3) = 0) ∧
      (1 : ℝ) * max (0 - 4) 0 = 0 ∧
      (∀ s, Continuous (fun t => field t s)) ∧
      (∃ K : NNReal, ∀ t, LipschitzWith K (field t)) ∧
      (∀ S₀, ∃ S : ℝ → ℝ, IsSol S ∧ S 0 = S₀) ∧
      (∀ S₁ S₂, IsSol S₁ → IsSol S₂ → S₁ 0 = S₂ 0 →
        ∀ t, 0 ≤ t → S₁ t = S₂ t) ∧
      (∀ S, IsSol S → 0 ≤ S 0 → ∀ t, 0 ≤ t → 0 ≤ S t) ∧
      ∀ A : ℝ, 0 < A → ∀ S : ℝ → ℝ, IsSol S → ∀ t, 0 ≤ t →
        HasDerivAt (fun u => A * S u) (A * field t (S t)) t :=
  MathlibExt.EarthScience.field_water_budget_capped_losses
    (fun _ => 3) (fun _ => 2) (fun _ => 2) (fun _ => 3)
    continuous_const (fun _ => by norm_num) continuous_const (fun _ => by norm_num)
    continuous_const (fun _ => by norm_num) continuous_const (fun _ => by norm_num)
    (τE := 2) (τR := 3) (kD := 1) (Sfc := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : min (2 : ℝ) (max 0 0 / 2) = 0 ∧ min (3 : ℝ) (max 0 0 / 3) = 0 :=
  budget.1 3

example : (1 : ℝ) * max (0 - 4) 0 = 0 := budget.2.1

example (s : ℝ) : Continuous (fun t => field t s) := budget.2.2.1 s

example : ∃ K : NNReal, ∀ t, LipschitzWith K (field t) := budget.2.2.2.1

example : field 3 (-2) = 5 ∧ field 3 1 = 25 / 6 ∧
    field 3 6 = -1 ∧ field 3 12 = -8 := by
  norm_num [field]

example : ∃ S : ℝ → ℝ, IsSol S ∧ S 0 = -2 ∧ HasDerivAt S 5 0 := by
  obtain ⟨S, hS, h0⟩ := budget.2.2.2.2.1 (-2)
  refine ⟨S, hS, h0, ?_⟩
  convert hS 0 le_rfl using 1; norm_num [field, h0]

example : ∃ S : ℝ → ℝ, IsSol S ∧ S 0 = 12 ∧ HasDerivAt S (-8) 0 ∧ 4 < S 0 ∧
    (∀ t, 0 ≤ t → 0 ≤ S t) ∧
    ∀ t, 0 ≤ t → HasDerivAt (fun u => 7 * S u) (7 * field t (S t)) t := by
  obtain ⟨S, hS, h0⟩ := budget.2.2.2.2.1 12
  refine ⟨S, hS, h0, ?_, by rw [h0]; norm_num, ?_, ?_⟩
  · convert hS 0 le_rfl using 1; norm_num [field, h0]
  · exact budget.2.2.2.2.2.2.1 S hS (by rw [h0]; norm_num)
  · exact budget.2.2.2.2.2.2.2 7 (by norm_num) S hS

example (S₁ S₂ : ℝ → ℝ) (hS₁ : IsSol S₁) (hS₂ : IsSol S₂)
    (h₁ : S₁ 0 = 1) (h₂ : S₂ 0 = 1) : S₁ 5 = S₂ 5 :=
  budget.2.2.2.2.2.1 S₁ S₂ hS₁ hS₂ (h₁.trans h₂.symm) 5 (by norm_num)

end MathlibExtTest.EarthScience.FieldWaterBudgetCappedLosses
