/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Measure.Lebesgue.AreaBySections
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for areas of planar sets from their vertical sections

The closed triangle with vertices `(0, 0)`, `(1, 0)` and `(1, 1)` has area `1 / 2`; the open unit
square has area `1`; and the closed unit square together with the whole vertical line `x = 0`
still has area `1`, since the section over an endpoint does not count, even when it is all of `ℝ`.
-/

open MeasureTheory Set

namespace MathlibExtTest.MeasureTheory.AreaBySections

-- The closed triangle with vertices `(0, 0)`, `(1, 0)` and `(1, 1)`, between `y = 0` and `y = x`.
example : volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} =
    ENNReal.ofReal (1 / 2) := by
  have hE : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst)))
  rw [volume_eq_ofReal_intervalIntegral_of_sections hE (f := fun _ => 0) (g := fun x => x)
    continuous_const continuous_id zero_le_one]
  · congr 1
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => x) (fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      simp only [sub_zero]
      exact max_eq_left hx.1), integral_id]
    norm_num
  · intro x hx y hy
    exact ⟨hx.1.le, hx.2.le, hy.1.le, hy.2.le⟩
  · intro x _ y hy
    exact ⟨hy.2.2.1, hy.2.2.2⟩
  · intro x hx
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h0 h1
    exact absurd ⟨h0, h1⟩ hx

-- The open unit square.
example : volume {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1} = 1 := by
  have hE : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const)))
  rw [volume_eq_ofReal_intervalIntegral_of_sections hE (f := fun _ => 0) (g := fun _ => 1)
    continuous_const continuous_const zero_le_one]
  · simp
  · intro x hx y hy
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  · intro x _ y hy
    exact ⟨hy.2.2.1.le, hy.2.2.2.le⟩
  · intro x hx
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro h0 h1
    exact absurd ⟨h0.le, h1.le⟩ hx

-- The closed unit square with the whole line `x = 0` added: the section over `x = 0` is `ℝ`.
example : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∪ {0} ×ˢ univ) = 1 := by
  have hE : MeasurableSet (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∪ {0} ×ˢ univ) :=
    (measurableSet_Icc.prod measurableSet_Icc).union
      ((measurableSet_singleton 0).prod MeasurableSet.univ)
  rw [volume_eq_ofReal_intervalIntegral_of_sections hE (f := fun _ => 0) (g := fun _ => 1)
    continuous_const continuous_const zero_le_one]
  · simp
  · intro x hx y hy
    exact Or.inl ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
  · intro x hx y hy
    rcases hy with ⟨-, hy⟩ | ⟨hx0, -⟩
    · exact hy
    · exact absurd (mem_singleton_iff.mp hx0) hx.1.ne'
  · intro x hx
    ext y
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_univ, and_true,
      mem_empty_iff_false, iff_false, not_or]
    refine ⟨fun h => hx h.1, fun h => hx ?_⟩
    rw [h]
    exact ⟨le_rfl, zero_le_one⟩

end MathlibExtTest.MeasureTheory.AreaBySections
