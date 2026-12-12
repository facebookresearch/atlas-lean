/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RegularArcBreakpoints
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

open RegularArcBreakpoints Set

-- Nonzero velocity does not imply injectivity: the square visits 1 at both −1 and 1.
example : let K := Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2
    let V := K ∩ (fun t : ℝ => t ^ 2) ⁻¹' {1}
    V.Finite ∧ -1 ∈ V ∧ 1 ∈ V := by
  refine ⟨finite_visits (isCompact_Icc.union isCompact_Icc) ?_ (finite_singleton 1),
    by norm_num, by norm_num⟩
  intro t ht
  refine ⟨_, ?_, (hasDerivAt_pow 2 t).hasDerivWithinAt⟩
  have hn : t ≠ 0 := by rintro rfl; norm_num at ht
  norm_num [hn]

private def turns : Set ℝ := {-1, 0, 1}
private noncomputable def cuts : Set ℝ := {0, 1 / 2, 1}

-- The cusp has distinct one-sided velocities, so it must be treated as a cut.
private theorem abs_partition : IsRegularSubdivision (fun t : ℝ => |t|) (-1) 1 turns := by
  refine ⟨by simp [turns], ?_, by simp [turns], by simp [turns], ?_⟩
  · intro t ht; simp only [turns, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  intro u _ v _ huv hgap
  have sides : v ≤ 0 ∨ 0 ≤ u := by
    by_contra! h
    exact disjoint_left.mp hgap (show (0 : ℝ) ∈ Ioo u v from ⟨h.2, h.1⟩) (by simp [turns])
  rcases sides with hv | hu
  · have he : EqOn (fun t : ℝ => |t|) (fun t : ℝ => -t) (Icc u v) :=
      fun _ ht => abs_of_nonpos (ht.2.trans hv)
    refine ⟨(contDiffOn_id.neg).congr (fun _ ht => he ht), fun t ht => ?_⟩
    rw [derivWithin_congr he (he ht), (hasDerivAt_id' t).fun_neg.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc huv t ht)]; norm_num
  · have he : EqOn (fun t : ℝ => |t|) id (Icc u v) := fun _ ht => abs_of_nonneg (hu.trans ht.1)
    refine ⟨contDiffOn_id.congr (fun _ ht => he ht), fun t ht => ?_⟩
    rw [derivWithin_congr he (he ht), (hasDerivAt_id t).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc huv t ht)]; norm_num

private theorem id_partition : IsRegularSubdivision (id : ℝ → ℝ) 0 1 cuts := by
  refine ⟨by simp [cuts], ?_, by simp [cuts], by simp [cuts], fun u _ v _ huv _ => ?_⟩
  · intro t ht; simp only [cuts, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num
  · exact ⟨contDiffOn_id, fun t ht => by
      rw [(hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc huv t ht)]; norm_num⟩

-- A mark made only by the second path inserts *both* return times on the first path.
example : ∃ P : Set ℝ, P.Finite ∧ IsRegularSubdivision (fun t : ℝ => |t|) (-1) 1
    (Icc (-1 : ℝ) 1 ∩ (fun t : ℝ => |t|) ⁻¹' P) ∧
    IsRegularSubdivision (id : ℝ → ℝ) 0 1 (Icc (0 : ℝ) 1 ∩ id ⁻¹' P) ∧
    ∀ t ∈ ({-(1 / 2), 1 / 2} : Set ℝ), t ∈ Icc (-1 : ℝ) 1 ∩ (fun s : ℝ => |s|) ⁻¹' P := by
  have he : (fun t : ℝ => |t|) '' Icc (-1 : ℝ) 1 = id '' Icc (0 : ℝ) 1 := by
    rw [image_id]; ext t; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨abs_nonneg _, abs_le.mpr hs⟩
    · intro ht; exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, abs_of_nonneg ht.1⟩
  obtain ⟨P, -, hP, -, -, hb, h₁, h₂⟩ := common_marked_values abs_partition id_partition he
  refine ⟨P, hP, h₁, h₂, ?_⟩
  have hm : (1 / 2 : ℝ) ∈ P := (hb (show (1 / 2 : ℝ) ∈ cuts by simp [cuts])).2
  intro t ht; simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl <;> constructor
  all_goals norm_num
  all_goals exact hm
