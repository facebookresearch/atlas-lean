/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.VolterraNormAttainment
import Mathlib.Tactic.Linarith

open MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator Set

local notation "V" => volterraOperator

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.3, Example 6.3.3, p. 250: the first update from
-- the constant one is 1+x. Its increment has supremum norm one, as in the planned norm lemma.
example : (∀ x : Icc (0 : ℝ) 1, (1 + V 1 : VolterraSpace) x = 1 + (x : ℝ)) ∧
    ‖V (1 : VolterraSpace)‖ = 1 := by
  obtain ⟨_, _, he, hn⟩ := volterra_norm_attained_on_one
  refine ⟨fun x ↦ ?_, hn⟩
  rw [add_apply, he]; rfl

-- For a unit input with primitive norm at least 1−ε the L¹ error from one sign is at most 2ε.
example (f : VolterraSpace) (hunit : ‖f‖ = 1) {ε : ℝ} (h : 1 - ε ≤ ‖V f‖) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ (∫ t in (0 : ℝ)..1, |volterraExtend f t - c|) ≤ 2 * ε := by
  obtain ⟨c, hc, hd⟩ := exists_const_l1_le_twice_volterra_deficit f
  rw [hunit] at hc hd
  refine ⟨c, ?_, by linarith⟩
  rcases le_total 0 c with hp | hm
  · exact Or.inl (by rwa [abs_of_nonneg hp] at hc)
  · rw [abs_of_nonpos hm] at hc; exact Or.inr (by linarith)

-- Different endpoint values force a strict loss, even if the input does not change sign.
example (f : VolterraSpace) (h : f ⟨0, by simp⟩ ≠ f ⟨1, by simp⟩) : ‖V f‖ < ‖f‖ := by
  have bound := volterraOperator.le_opNorm f
  rw [volterra_norm_attained_on_one.1, one_mul] at bound
  apply lt_of_le_of_ne bound
  intro he
  obtain ⟨c, hc⟩ := (norm_volterra_apply_eq_iff_const f).mp he
  exact h ((hc _).trans (hc _).symm)

-- A negative constant, not just the positive unit input, attains equality.
example : let f : VolterraSpace := BoundedContinuousFunction.const _ (-3 : ℝ)
    ‖V f‖ = 3 := by
  let f : VolterraSpace := BoundedContinuousFunction.const _ (-3 : ℝ)
  change ‖V f‖ = 3
  rw [(norm_volterra_apply_eq_iff_const f).mpr ⟨-3, fun _ ↦ rfl⟩]
  apply le_antisymm
  · exact (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 3)).mpr
      (fun x ↦ by change ‖(-3 : ℝ)‖ ≤ 3; norm_num)
  · have h := f.norm_coe_le_norm (⟨1, by simp⟩ : Icc (0 : ℝ) 1)
    change ‖(-3 : ℝ)‖ ≤ ‖f‖ at h; norm_num at h; exact h
