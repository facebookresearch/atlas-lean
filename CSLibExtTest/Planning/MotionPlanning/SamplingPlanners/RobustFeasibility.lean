/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.SamplingPlanners.RobustFeasibility

open MeasureTheory

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-! # Tests for robust feasibility and graph success

Concrete checks: zero-edge success and its failure on a boundary start, the bounded
reachability fold evaluated by `decide`, the gap between fixed-radius open and closed
clearance, a goal that is open relative to the free set but not open, and a box law that
is not open-positive on the ambient space.
-/

/-- A start in the goal succeeds through the zero-edge path. -/
theorem test_goalReached_refl : GoalReached [(0 : ℕ)] [] 0 {0} := by
  exact ⟨0, List.mem_singleton_self 0, rfl, 0, ⟨PPath.refl 0⟩⟩

/-- Success needs a vertex in the goal itself: a start on the boundary of an open goal,
with no edges, does not succeed. -/
theorem test_not_goalReached_boundary : ¬ GoalReached ([0] : List ℝ) [] 0 (Set.Ioo 0 1) := by
  rintro ⟨v, hvmem, hvgoal, _, ⟨p⟩⟩
  have hv : v = 0 := List.mem_singleton.mp hvmem
  subst hv
  cases p with
  | refl => exact lt_irrefl 0 (Set.mem_Ioo.mp hvgoal).1
  | step _ hmem => exact (List.not_mem_nil hmem).elim

/-- The bounded fold reaches the end of a two-edge chain. -/
theorem test_mem_reachableFrom : (2 : ℕ) ∈ reachableFrom [(0, 1), (1, 2)] 0 := by
  decide

/-- The bounded fold does not reach a vertex outside the chain. -/
theorem test_not_mem_reachableFrom : (3 : ℕ) ∉ reachableFrom [(0, 1), (1, 2)] 0 := by
  decide

/-- In the free set `(-1, 1)`, the constant path at `0` has an open radius-one thickening
inside the free set but no strong clearance of radius one. -/
theorem test_thickening_not_strongClearance :
    Metric.thickening 1 (Set.range (Path.refl (0 : ℝ))) ⊆ Set.Ioo (-1) 1 ∧
      ¬ StrongClearance (Set.Ioo (-1 : ℝ) 1) 1 (Path.refl (0 : ℝ)) := by
  constructor
  · intro x hx
    rw [Metric.mem_thickening_iff] at hx
    obtain ⟨y, hy, hdist⟩ := hx
    obtain ⟨t, rfl⟩ := Set.mem_range.mp hy
    have h0 : (Path.refl (0 : ℝ)) t = 0 := rfl
    rw [h0, Real.dist_eq, sub_zero, abs_lt] at hdist
    exact hdist
  · intro h
    have hσ : (Path.refl (0 : ℝ)) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := rfl
    have hsub := (h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).2
    rw [hσ] at hsub
    have h01 : (1 : ℝ) ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_one]
    exact lt_irrefl 1 (Set.mem_Ioo.mp (hsub h01)).2

/-- Some region problem has a goal that is open relative to the free set but not open. -/
theorem test_isGoalRelOpen_not_isOpen :
    ∃ P : RegionProblem ℝ, P.IsGoalRelOpen ∧ ¬ IsOpen P.goal := by
  refine ⟨⟨Set.Icc 0 2, 0, Set.Ico 0 1, ?_, ?_⟩, ⟨Set.Ioo (-1) 1, isOpen_Ioo, ?_⟩, ?_⟩
  · exact Set.left_mem_Icc.mpr (by norm_num)
  · intro x hx
    rw [Set.mem_Ico] at hx
    rw [Set.mem_Icc]
    exact ⟨hx.1, le_trans hx.2.le (by norm_num)⟩
  · change Set.Ioo (-1 : ℝ) 1 ∩ Set.Icc 0 2 = Set.Ico 0 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, -⟩
      exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩
  · change ¬ IsOpen (Set.Ico (0 : ℝ) 1)
    intro hopen
    have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := Set.left_mem_Ico.mpr zero_lt_one
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen 0 h0
    have hmem : (-ε / 2 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith
    have hle := (Set.mem_Ico.mp (hsub hmem)).1
    linarith

/-- A coordinate is bounded by the Euclidean norm. -/
private theorem coord_abs_le_norm (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |WithLp.ofLp y i| ≤ ‖y‖ := by
  have hle : ‖WithLp.ofLp y i‖ ^ 2 ≤ ∑ j, ‖WithLp.ofLp y j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖WithLp.ofLp y j‖) (Finset.mem_univ i)
  have h1 : √(‖WithLp.ofLp y i‖ ^ 2) ≤ √(∑ j, ‖WithLp.ofLp y j‖ ^ 2) :=
    Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (norm_nonneg _)] at h1
  rw [← Real.norm_eq_abs, EuclideanSpace.norm_eq]
  exact h1

/-- The Euclidean unit-square law vanishes on a nonempty open set, so it is not
open-positive on the ambient space. -/
theorem test_euclidLaw_not_openPos :
    ∃ A : Set (EuclideanSpace ℝ (Fin 2)), IsOpen A ∧ A.Nonempty ∧
      (SourceBox.unitCube 2 le_rfl).euclidLaw A = 0 := by
  refine ⟨Metric.ball (WithLp.toLp 2 fun _ => (5 : ℝ)) 1, Metric.isOpen_ball, ?_, ?_⟩
  · exact Set.nonempty_of_mem (Metric.mem_ball_self zero_lt_one)
  · refine measure_mono_null ?_ (SourceBox.euclidLaw_compl_euclidCarrier _)
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    intro hxc
    have hmem : WithLp.ofLp x ∈ (SourceBox.unitCube 2 le_rfl).carrier :=
      Set.mem_preimage.mp hxc
    have h0 : WithLp.ofLp x 0 ∈ Set.Ioo (0 : ℝ) 1 := Set.mem_univ_pi.mp hmem 0
    have hlt : WithLp.ofLp x 0 < 1 := (Set.mem_Ioo.mp h0).2
    have hnorm := coord_abs_le_norm (x - WithLp.toLp 2 fun _ => (5 : ℝ)) 0
    simp only [WithLp.ofLp_sub, Pi.sub_apply] at hnorm
    have h4 : (4 : ℝ) < |WithLp.ofLp x 0 - 5| := by
      rw [abs_of_neg (by linarith : WithLp.ofLp x 0 - 5 < 0)]
      linarith
    linarith

end Cslib.Planning.MotionPlanning.SamplingPlanners
