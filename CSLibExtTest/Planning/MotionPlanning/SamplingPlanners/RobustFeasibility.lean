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

/-- Oracles on the line: everything free, identity steering, unit cost
between distinct points, radius `2`; the link test is the parameter. -/
noncomputable def lineOracles (linkOk : Bool) : Oracles ℝ where
  free := fun _ => true
  link := fun _ _ => linkOk
  steer := fun _ s => s
  cost := fun a b => if a = b then 0 else 1
  radius := 2
  cost_nonneg := fun a b => by
    show (0 : ℚ) ≤ (if a = b then 0 else 1)
    by_cases h : a = b
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact zero_le_one
  cost_self := fun a => by
    show (if a = a then (0 : ℚ) else 1) = 0
    exact ite_eq_left rfl
  cost_pos := fun a b h => by
    show (0 : ℚ) < (if a = b then 0 else 1)
    rw [ite_eq_right h]
    exact zero_lt_one

/-- The sPRM edge test is symmetric. -/
private theorem lineEdge_symm {C : Type} [DecidableEq C] (O : Oracles C)
    (u v : C) (h : edgeCond O u v = true) : edgeCond O v u = true := by
  have hE := of_decide_eq_true h
  show decide (IsSprmEdge O v u) = true
  rw [decide_eq_true_eq]
  exact ⟨Ne.symm hE.1, hE.2.2.1, hE.2.1, hE.2.2.2.2, hE.2.2.2.1⟩

/-- A tested pair of vertices contributes one directed edge to the
forward pair list. -/
private theorem lineEdge_or_mem {C : Type} [DecidableEq C] (O : Oracles C)
    (u v : C) (l : List C) (hu : u ∈ l) (hv : v ∈ l)
    (huv : edgeCond O u v = true) :
    (u, v) ∈ allPairs O l ∨ (v, u) ∈ allPairs O l := by
  revert hu hv
  induction l with
  | nil =>
    intro hu hv
    exact (List.not_mem_nil hu).elim
  | cons a t ih =>
    intro hu hv
    simp only [allPairs]
    by_cases hua : u = a
    · subst u
      by_cases hva : v = a
      · subst v
        have hE := of_decide_eq_true huv
        exact (hE.1 rfl).elim
      · have hvt : v ∈ t := by
          rw [List.mem_cons] at hv
          exact hv.resolve_left hva
        have hmem : (a, v) ∈ pairsWith O a t := by
          simp only [pairsWith, List.mem_map]
          exact ⟨v, List.mem_filter.mpr ⟨hvt, huv⟩, rfl⟩
        rw [List.mem_append, List.mem_append]
        exact Or.inl (Or.inl hmem)
    · have hut : u ∈ t := by
        rw [List.mem_cons] at hu
        exact hu.resolve_left hua
      by_cases hva : v = a
      · subst v
        have hvu := lineEdge_symm O u a huv
        have hmem : (a, u) ∈ pairsWith O a t := by
          simp only [pairsWith, List.mem_map]
          exact ⟨u, List.mem_filter.mpr ⟨hut, hvu⟩, rfl⟩
        rw [List.mem_append, List.mem_append]
        exact Or.inr (Or.inl hmem)
      · have hvt : v ∈ t := by
          rw [List.mem_cons] at hv
          exact hv.resolve_left hva
        have hih := ih hut hvt
        rw [List.mem_append, List.mem_append]
        obtain h | h := hih
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

/-- A tested pair of vertices gives a directed sPRM edge. -/
private theorem lineEdge_mem_of {C : Type} [DecidableEq C] (O : Oracles C)
    (u v : C) (l : List C) (hu : u ∈ l) (hv : v ∈ l)
    (huv : edgeCond O u v = true) :
    (u, v) ∈ withReversals (allPairs O l) := by
  have h := lineEdge_or_mem O u v l hu hv huv
  simp only [withReversals, List.mem_append]
  cases h with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (List.mem_map.mpr ⟨(v, u), h, rfl⟩)

/-- Every forward pair-list edge joins listed vertices and passes the
edge test. -/
private theorem lineEdge_fwd_mem {C : Type} [DecidableEq C] (O : Oracles C)
    (x y : C) (l : List C) (h : (x, y) ∈ allPairs O l) :
    x ∈ l ∧ y ∈ l ∧ edgeCond O x y = true := by
  revert h
  induction l with
  | nil =>
    intro h
    simp only [allPairs] at h
    exact (List.not_mem_nil h).elim
  | cons a t ih =>
    intro h
    simp only [allPairs, List.mem_append] at h
    cases h with
    | inl h =>
      simp only [pairsWith, List.mem_map] at h
      obtain ⟨z, hz, hxy⟩ := h
      have hxy' : (a, z) = (x, y) := hxy
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨hax, hzy⟩ := hxy'
      rw [List.mem_filter] at hz
      obtain ⟨hzt, hcond⟩ := hz
      refine ⟨?_, ?_, ?_⟩
      · rw [← hax, List.mem_cons]
        exact Or.inl rfl
      · rw [← hzy, List.mem_cons]
        exact Or.inr hzt
      · rw [← hax, ← hzy]
        exact hcond
    | inr h =>
      obtain ⟨hx, hy, he⟩ := ih h
      refine ⟨?_, ?_, he⟩
      · rw [List.mem_cons]
        exact Or.inr hx
      · rw [List.mem_cons]
        exact Or.inr hy

/-- With the link accepted, one sample at the goal makes the native
sPRM run succeed. -/
theorem test_sprmSuccess_line :
    (fun _ => (1 : ℝ)) ∈ sprmSuccess (lineOracles true) 0 {1} 1 := by
  have h0V : (0 : ℝ) ∈ sprmVertices (lineOracles true) 0
      (rawPrefix 1 (fun _ => (1 : ℝ))) := by
    simp only [sprmVertices]
    rw [List.mem_dedup, List.mem_cons]
    exact Or.inl rfl
  have h1V : (1 : ℝ) ∈ sprmVertices (lineOracles true) 0
      (rawPrefix 1 (fun _ => (1 : ℝ))) := by
    simp only [sprmVertices]
    rw [List.mem_dedup, List.mem_cons]
    refine Or.inr (List.mem_filter.mpr ⟨?_, rfl⟩)
    simp only [rawPrefix]
    rw [List.mem_ofFn]
    exact ⟨0, rfl⟩
  have hEdge : edgeCond (lineOracles true) (0 : ℝ) (1 : ℝ) = true := by
    show decide (IsSprmEdge (lineOracles true) 0 1) = true
    rw [decide_eq_true_eq]
    refine ⟨by norm_num, ?_, ?_, rfl, rfl⟩
    · show (if (0 : ℝ) = 1 then (0 : ℚ) else 1) ≤ 2
      rw [ite_eq_right (by norm_num)]
      norm_num
    · show (if (1 : ℝ) = 0 then (0 : ℚ) else 1) ≤ 2
      rw [ite_eq_right (by norm_num)]
      norm_num
  have h01E : ((0 : ℝ), 1) ∈ sprmEdges (lineOracles true) 0
      (rawPrefix 1 (fun _ => (1 : ℝ))) := by
    simp only [sprmEdges]
    exact lineEdge_mem_of _ _ _ _ h0V h1V hEdge
  simp only [sprmSuccess, Set.mem_ofPred_eq]
  exact ⟨1, h1V, rfl, 1, ⟨PPath.step (PPath.refl 0) h01E⟩⟩

/-- With the link rejected, the same native sPRM run fails: the goal
vertex is present but unreachable. -/
theorem test_not_sprmSuccess_line :
    (fun _ => (1 : ℝ)) ∉ sprmSuccess (lineOracles false) 0 {1} 1 := by
  simp only [sprmSuccess, Set.mem_ofPred_eq]
  rintro ⟨v, hvV, hvT, k, ⟨p⟩⟩
  cases p with
  | refl =>
    have h01 : (0 : ℝ) ≠ 1 := by norm_num
    exact (h01 hvT).elim
  | step _ hmem =>
    have hv1 : v = 1 := hvT
    subst hv1
    simp only [sprmEdges, withReversals, List.mem_append] at hmem
    cases hmem with
    | inl h =>
      have h3 := lineEdge_fwd_mem _ _ _ _ h
      have hE := of_decide_eq_true h3.2.2
      exact Bool.false_ne_true hE.2.2.2.1
    | inr h =>
      rw [List.mem_map] at h
      obtain ⟨x, hx, -⟩ := h
      obtain ⟨a, b⟩ := x
      have h3 := lineEdge_fwd_mem _ _ _ _ hx
      have hE := of_decide_eq_true h3.2.2
      exact Bool.false_ne_true hE.2.2.2.1

end Cslib.Planning.MotionPlanning.SamplingPlanners
