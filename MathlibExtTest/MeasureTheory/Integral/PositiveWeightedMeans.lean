/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Integral.PositiveWeightedMeans
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set MeasureTheory intervalIntegral

-- Lebl's unweighted mean is attained by f, including when f is constant on the interval.
example {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, (∫ t in a..b, f t) = f c * (b - a) := by
  let y := (∫ t in a..b, f t) / (b - a)
  have hd := sub_pos.mpr hab
  have hw : ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧ (∀ t ∈ Icc a b, 0 < w t) ∧
      (∫ t in a..b, w t) = 1 ∧ (∫ t in a..b, w t * f t) = y := by
    refine ⟨fun _ => (b - a)⁻¹, continuousOn_const, fun _ _ => inv_pos.mpr hd, ?_, ?_⟩
    · simp [intervalIntegral.integral_const, smul_eq_mul, hd.ne']
    · rw [intervalIntegral.integral_const_mul]; dsimp [y]; ring
  have h := (exists_positive_density_mean_iff hab hf y).mp hw
  have hval : y ∈ f '' Icc a b := by
    rcases h with hc | ⟨⟨s, hs, hsy⟩, t, ht, hyt⟩
    · exact ⟨a, left_mem_Icc.mpr hab.le, hc a (left_mem_Icc.mpr hab.le)⟩
    · exact isPreconnected_Icc.intermediate_value hs ht hf ⟨hsy.le, hyt.le⟩
  obtain ⟨c, hc, he⟩ := hval
  exact ⟨c, hc, (div_eq_iff hd.ne').mp he.symm⟩

-- For the identity on [0,1], this is the open interval: every interior mean is possible,
-- and neither endpoint is attainable by a strictly positive continuous density.
example (y : ℝ) : (∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 1) ∧ (∀ x ∈ Icc 0 1, 0 < w x) ∧
    (∫ x in (0 : ℝ)..1, w x) = 1 ∧ (∫ x in (0 : ℝ)..1, w x * x) = y) ↔ y ∈ Ioo 0 1 := by
  refine (exists_positive_density_mean_iff (f := id) zero_lt_one
    continuous_id.continuousOn y).trans ?_
  constructor
  · rintro (hc | ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩)
    · have h₀ := hc 0 (by norm_num [mem_Icc]); have h₁ := hc 1 (by norm_num [mem_Icc])
      simp only [id_eq] at h₀ h₁; linarith
    · exact ⟨hs.1.trans_lt hs', ht'.trans_le ht.2⟩
  · intro hy; exact Or.inr ⟨⟨0, by norm_num [mem_Icc], hy.1⟩, 1, by norm_num [mem_Icc], hy.2⟩

-- The alternative for a constant is essential: no values strictly bracket its mean.
example {a b z : ℝ} (hab : a < b) : ∃ w : ℝ → ℝ, ContinuousOn w (Icc a b) ∧
    (∀ t ∈ Icc a b, 0 < w t) ∧ (∫ t in a..b, w t) = 1 ∧ (∫ t in a..b, w t * z) = z :=
  (exists_positive_density_mean_iff (f := fun _ => z) hab continuousOn_const z).mpr
    (Or.inl fun _ _ => rfl)
