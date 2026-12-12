/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.AcyclicOpenCover
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-! Sharpness for the two-point sphere and the circle, including its actual hemisphere overlaps. -/

open AcyclicOpenCover Set Metric NormedSpace
noncomputable section
namespace AcyclicOpenCoverTest

private abbrev V := EuclideanSpace ℝ (Fin 2)
private def vector (a b : ℝ) : V := WithLp.toLp 2 ![a, b]
private lemma nonzero (a b : ℝ) (ha : a ≠ 0) : vector a b ≠ 0 :=
  fun h ↦ ha (congrArg (fun v : V ↦ v 0) h)
private def point (a b : ℝ) (ha : a ≠ 0) : Round 1 := ⟨normalize (vector a b),
  mem_sphere_zero_iff_norm.mpr (norm_normalize (nonzero a b ha))⟩
private lemma onX (a b : ℝ) (ha : a ≠ 0) : point a b ha ∈ hemisphere 1 (some 0) ↔ 0 < a := by
  rw [hemisphere_some]; change 0 < ‖vector a b‖⁻¹ * a ↔ _
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (nonzero a b ha)))
private lemma onY (a b : ℝ) (ha : a ≠ 0) : point a b ha ∈ hemisphere 1 (some 1) ↔ 0 < b := by
  rw [hemisphere_some]; change 0 < ‖vector a b‖⁻¹ * b ↔ _
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr (nonzero a b ha)))
private lemma onD (a b : ℝ) (ha : a ≠ 0) : point a b ha ∈ hemisphere 1 none ↔ a + b < 0 := by
  rw [hemisphere_none, Fin.sum_univ_two]
  change ‖vector a b‖⁻¹ * a + ‖vector a b‖⁻¹ * b < 0 ↔ _
  rw [← mul_add]
  have h := inv_pos.mpr (norm_pos_iff.mpr (nonzero a b ha))
  exact ⟨fun e ↦ lt_of_not_ge (fun w ↦ (mul_nonneg h.le w).not_gt e), mul_neg_of_pos_of_neg h⟩

-- On S¹ the three arcs intersect pairwise but have no common point; their nerve is
-- the triangle boundary, not a filled triangle. The three chosen directions are explicit.
example : let A := hemisphere 1 (some 0); let B := hemisphere 1 (some 1); let C := hemisphere 1 none
    (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty ∧ A ∩ B ∩ C = ∅ := by
  dsimp only
  refine ⟨⟨point 1 1 one_ne_zero, (onX ..).mpr (by norm_num), (onY ..).mpr (by norm_num)⟩,
    ⟨point 1 (-2) one_ne_zero, (onX ..).mpr (by norm_num), (onD ..).mpr (by norm_num)⟩,
    ⟨point (-2) 1 (by norm_num), (onY ..).mpr (by norm_num), (onD ..).mpr (by norm_num)⟩, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr; rintro x ⟨⟨hx, hy⟩, hd⟩
  have h₀ := (hemisphere_some 1 0 x).mp hx
  have h₁ := (hemisphere_some 1 1 x).mp hy
  have h := (hemisphere_none 1 x).mp hd; rw [Fin.sum_univ_two] at h; linarith

-- Two open sets never suffice on the circle if all nonempty intersections are acyclic.
example (U : Bool → Set (Round 1)) (ho : ∀ i, IsOpen (U i)) (hc : (⋃ i, U i) = univ) :
    ¬ ∀ s : Finset Bool, s.Nonempty → (⋂ i ∈ s, U i) = ∅ ∨
      ∀ j, Vanishes (AddCommGrpCat.of ℤ) j (⋂ i ∈ s, U i : Set (Round 1)) := by
  intro h; have e := sphere_lower_bound 1 U ho hc h; norm_num at e

example : hemisphere 0 (some 0) ∩ hemisphere 0 none = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; rintro x ⟨ha, hb⟩
  have h := (hemisphere_some 0 0 x).mp ha
  have hn := (hemisphere_none 0 x).mp hb
  exact not_lt_of_gt h (by simpa using hn)

end AcyclicOpenCoverTest
