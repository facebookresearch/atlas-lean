/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.SamplingPlanners.Optimality

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-! # Tests for robust optimality and graph costs

Concrete checks: the goal and closure-of-goal views of the graph cost differ at a
boundary start with no edges, the length of a segment, the guards against a zero measure
and an infinite optimum, and a boundary-contact path with weak but no strong clearance.
-/

/-- At a start on the boundary of an open goal, with no edges, the goal view is `⊤` and the
closure view is `0`. -/
theorem test_graphBestCost_goal_closure :
    graphBestCost (fun σ => pathLength σ) ([0] : List ℝ) [] 0 (Set.Ioo 0 1) = ⊤ ∧
      graphBestCost (fun σ => pathLength σ) ([0] : List ℝ) [] 0 (closure (Set.Ioo 0 1)) = 0 := by
  constructor
  · unfold graphBestCost
    simp only [iInf_eq_top]
    intro v hvV hvT _ _
    have hv : v = 0 := List.mem_singleton.mp hvV
    subst hv
    exact False.elim (lt_irrefl 0 (Set.mem_Ioo.mp hvT).1)
  · have h0T : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact Set.left_mem_Icc.mpr zero_le_one
    refine le_antisymm ?_ bot_le
    refine iInf_le_of_le (0 : ℝ) ?_
    refine iInf_le_of_le (List.mem_singleton_self 0) ?_
    refine iInf_le_of_le h0T ?_
    refine iInf_le_of_le (0 : ℕ) ?_
    refine iInf_le_of_le (PPath.refl (0 : ℝ)) ?_
    change pathLength (PPath.refl (0 : ℝ)).realize ≤ 0
    rw [PPath.realize_refl, pathLength_refl]

/-- The straight segment from `0` to `1` has length `1`. -/
theorem test_pathLength_segment : pathLength (Path.segment (0 : ℝ) 1) = 1 := by
  rw [pathLength_segment, edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one,
    ENNReal.ofReal_one]

/-- The zero measure does not satisfy the almost-everywhere kernel. -/
theorem test_not_almostSurelyOptimal_zero :
    ¬ AlmostSurelyOptimal (0 : Measure Unit) (fun _ _ => 0) 0 := by
  rintro ⟨hprob, -, -⟩
  have h1 := @measure_univ _ _ _ hprob
  have h0 : (0 : Measure Unit) Set.univ = 0 := rfl
  rw [h0] at h1
  exact zero_ne_one h1

/-- An always-infinite cost with an infinite optimum does not satisfy the kernel. -/
theorem test_not_almostSurelyOptimal_top :
    ¬ AlmostSurelyOptimal (Measure.dirac ()) (fun _ _ => ⊤) ⊤ := by
  rintro ⟨-, hlt, -⟩
  exact lt_irrefl ⊤ hlt

/-- The free set outside the two open unit balls centred at `(0, 0, 1)` and `(0, 0, -1)`. -/
noncomputable def boundaryContactFree : Set (EuclideanSpace ℝ (Fin 3)) :=
  (Metric.ball (WithLp.toLp 2 ![0, 0, 1]) 1 ∪ Metric.ball (WithLp.toLp 2 ![0, 0, -1]) 1)ᶜ

/-- The straight path from `(-1, 0, 0)` to `(1, 0, 0)`, touching both balls at the origin. -/
noncomputable def boundaryContactPath :
    Path (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ![1, 0, 0]) :=
  Path.segment _ _

/-- Explicit points agree when their coordinates agree. -/
private theorem toLp3_eq {a b c d e f : ℝ} (h0 : a = d) (h1 : b = e) (h2 : c = f) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![d, e, f] := by
  congr 1
  funext i
  fin_cases i
  · change (![a, b, c] : Fin 3 → ℝ) (0 : Fin 3) = ![d, e, f] 0
    simp only [Matrix.cons_val_zero]
    exact h0
  · change (![a, b, c] : Fin 3 → ℝ) (1 : Fin 3) = ![d, e, f] 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact h1
  · change (![a, b, c] : Fin 3 → ℝ) (2 : Fin 3) = ![d, e, f] 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact h2

/-- Subtraction of explicit points is coordinatewise. -/
private theorem toLp3_sub (a b c d e f : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) - WithLp.toLp 2 ![d, e, f] =
      WithLp.toLp 2 ![a - d, b - e, c - f] := by
  rw [← WithLp.toLp_sub]
  congr 1
  funext i
  fin_cases i
  · change ((![a, b, c] - ![d, e, f] : Fin 3 → ℝ)) (0 : Fin 3) = ![a - d, b - e, c - f] 0
    simp only [Pi.sub_apply, Matrix.cons_val_zero]
  · change ((![a, b, c] - ![d, e, f] : Fin 3 → ℝ)) (1 : Fin 3) = ![a - d, b - e, c - f] 1
    simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  · change ((![a, b, c] - ![d, e, f] : Fin 3 → ℝ)) (2 : Fin 3) = ![a - d, b - e, c - f] 2
    simp only [Pi.sub_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

/-- Affine combinations of explicit points are coordinatewise. -/
private theorem toLp3_lineMap (s a b c d e f : ℝ) :
    s • ((WithLp.toLp 2 ![d, e, f] : EuclideanSpace ℝ (Fin 3)) - WithLp.toLp 2 ![a, b, c]) +
        WithLp.toLp 2 ![a, b, c] =
      WithLp.toLp 2 ![s * (d - a) + a, s * (e - b) + b, s * (f - c) + c] := by
  rw [toLp3_sub, ← WithLp.toLp_smul, ← WithLp.toLp_add]
  congr 1
  funext i
  fin_cases i
  · change ((s • ![d - a, e - b, f - c] + ![a, b, c] : Fin 3 → ℝ)) (0 : Fin 3) =
      ![s * (d - a) + a, s * (e - b) + b, s * (f - c) + c] (0 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
  · change ((s • ![d - a, e - b, f - c] + ![a, b, c] : Fin 3 → ℝ)) (1 : Fin 3) =
      ![s * (d - a) + a, s * (e - b) + b, s * (f - c) + c] (1 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul]
  · change ((s • ![d - a, e - b, f - c] + ![a, b, c] : Fin 3 → ℝ)) (2 : Fin 3) =
      ![s * (d - a) + a, s * (e - b) + b, s * (f - c) + c] (2 : Fin 3)
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul]

/-- Zero as an explicit point. -/
private theorem toLp3_zero :
    (0 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 0] := by
  rw [← WithLp.toLp_zero 2]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Squared norm of an explicit point. -/
private theorem normSq_toLp3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]

/-- Squared distance of explicit points. -/
private theorem distSq_toLp3 (a b c d e f : ℝ) :
    dist (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![d, e, f]) ^ 2 =
      (a - d) ^ 2 + (b - e) ^ 2 + (c - f) ^ 2 := by
  rw [dist_eq_norm, toLp3_sub, normSq_toLp3]

/-- The line coordinate is `2`-Lipschitz. -/
private theorem lip_line (x y : ℝ) : |(2 * x - 1) - (2 * y - 1)| ≤ 2 * |x - y| := by
  have h : (2 * x - 1) - (2 * y - 1) = 2 * (x - y) := by ring
  rw [h, abs_mul]
  norm_num

/-- The tent coordinate is Lipschitz in `t`. -/
private theorem lip_tent (α x y : ℝ) :
    |α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|)| ≤ |α| * (2 * |x - y|) := by
  have h1 : α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|) =
      α * (|2 * y - 1| - |2 * x - 1|) := by ring
  have h2 : (2 * y - 1) - (2 * x - 1) = 2 * (y - x) := by ring
  have h3 : |(|2 * y - 1| - |2 * x - 1|)| ≤ 2 * |x - y| := by
    have h4 := abs_abs_sub_abs_le_abs_sub (2 * y - 1) (2 * x - 1)
    rw [h2, abs_mul] at h4
    rw [abs_sub_comm y x] at h4
    have h5 : |(2 : ℝ)| = 2 := by norm_num
    rw [h5] at h4
    exact h4
  rw [h1, abs_mul]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- Norm bound for explicit points with zero third coordinate. -/
private theorem norm_toLp_le (A B : ℝ) :
    ‖(WithLp.toLp 2 ![A, B, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ |A| + |B| := by
  have hle : ‖(WithLp.toLp 2 ![A, B, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (|A| + |B|) ^ 2 := by
    rw [normSq_toLp3]
    nlinarith [sq_abs A, sq_abs B, mul_nonneg (abs_nonneg A) (abs_nonneg B)]
  have hab := abs_le_of_sq_le_sq hle (add_nonneg (abs_nonneg A) (abs_nonneg B))
  rw [abs_of_nonneg (norm_nonneg _)] at hab
  exact hab

/-- Norm of a middle-coordinate point. -/
private theorem norm_toLp010 (M : ℝ) :
    ‖(WithLp.toLp 2 ![0, M, 0] : EuclideanSpace ℝ (Fin 3))‖ = |M| := by
  have hsq : ‖(WithLp.toLp 2 ![0, M, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = M ^ 2 := by
    rw [normSq_toLp3]
    ring
  have h1 := sq_le_sq.mp (le_of_eq hsq)
  have h2 := sq_le_sq.mp (le_of_eq hsq.symm)
  rw [abs_of_nonneg (norm_nonneg _)] at h1 h2
  exact le_antisymm h1 h2

/-- Lower bound for the squared distance of a tent slice from the axis. -/
private theorem tent_lb (u α : ℝ) :
    α ^ 2 / (1 + α ^ 2) ≤ u ^ 2 + (α * (1 - |u|)) ^ 2 := by
  have hpos : (0 : ℝ) < 1 + α ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have huv : u ^ 2 = (1 - (1 - |u|)) ^ 2 := by
    have h1 : (1 : ℝ) - (1 - |u|) = |u| := by ring
    rw [h1, sq_abs]
  rw [huv]
  have hsq := sq_nonneg ((1 + α ^ 2) * (1 - |u|) - 1)
  linear_combination hsq

/-- Slice points with zero third coordinate lie in the free set. -/
private theorem slice_mem_free (x y : ℝ) :
    (WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ boundaryContactFree := by
  simp only [boundaryContactFree, Set.mem_compl_iff, Set.mem_union, Metric.mem_ball, not_or,
    not_lt]
  refine ⟨?_, ?_⟩
  · have h2 : (1 : ℝ) ^ 2 ≤ dist (WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![0, 0, 1]) ^ 2 := by
      rw [distSq_toLp3]
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hab := abs_le_of_sq_le_sq h2 dist_nonneg
    rw [abs_one] at hab
    exact hab
  · have h2 : (1 : ℝ) ^ 2 ≤ dist (WithLp.toLp 2 ![x, y, 0] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![0, 0, -1]) ^ 2 := by
      rw [distSq_toLp3]
      nlinarith [sq_nonneg x, sq_nonneg y]
    have hab := abs_le_of_sq_le_sq h2 dist_nonneg
    rw [abs_one] at hab
    exact hab

/-- The straight path traverses the segment explicitly. -/
private theorem seg_pt (t : unitInterval) :
    boundaryContactPath t =
      (WithLp.toLp 2 ![2 * (t : ℝ) - 1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  unfold boundaryContactPath
  rw [Path.segment_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, toLp3_lineMap]
  apply toLp3_eq <;> ring

/-- The tent homotopy map is jointly continuous. -/
private theorem tent_cont : Continuous (fun p : unitInterval × unitInterval =>
    (WithLp.toLp 2 ![2 * (p.2:ℝ) - 1, (p.1:ℝ) * (1 - |2 * (p.2:ℝ) - 1|), 0] :
      EuclideanSpace ℝ (Fin 3))) := by
  have h1 : Continuous (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hX : Continuous (fun p : unitInterval × unitInterval => 2 * (p.2:ℝ) - 1) :=
    Continuous.sub (h2.const_mul 2) continuous_const
  have hY : Continuous (fun p : unitInterval × unitInterval => 1 - |2 * (p.2:ℝ) - 1|) :=
    Continuous.sub continuous_const hX.abs
  refine (PiLp.continuous_toLp 2 _).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · change Continuous fun p : unitInterval × unitInterval =>
      ![2 * (p.2:ℝ) - 1, (p.1:ℝ) * (1 - |2 * (p.2:ℝ) - 1|), 0] (0 : Fin 3)
    simp only [Matrix.cons_val_zero]
    exact hX
  · change Continuous fun p : unitInterval × unitInterval =>
      ![2 * (p.2:ℝ) - 1, (p.1:ℝ) * (1 - |2 * (p.2:ℝ) - 1|), 0] (1 : Fin 3)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact h1.mul hY
  · change Continuous fun p : unitInterval × unitInterval =>
      ![2 * (p.2:ℝ) - 1, (p.1:ℝ) * (1 - |2 * (p.2:ℝ) - 1|), 0] (2 : Fin 3)
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact continuous_const

/-- Each fixed-`α` slice of the tent map is continuous. -/
private theorem tent_slice_cont (α : unitInterval) :
    Continuous (fun t : unitInterval =>
      (WithLp.toLp 2 ![2 * (t : ℝ) - 1, (α : ℝ) * (1 - |2 * (t : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3))) := by
  have hpair : Continuous (fun t : unitInterval => (α, t)) :=
    continuous_const.prodMk continuous_id
  exact tent_cont.comp hpair

/-- The `α = 0` slice is the straight path. -/
private theorem tent_zero (t : unitInterval) :
    (WithLp.toLp 2 ![2 * (t : ℝ) - 1, ((0 : unitInterval) : ℝ) * (1 - |2 * (t : ℝ) - 1|),
      0] : EuclideanSpace ℝ (Fin 3)) = boundaryContactPath t := by
  have h0c : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [seg_pt t]
  refine toLp3_eq rfl ?_ rfl
  rw [h0c, zero_mul]

/-- Every slice fixes the endpoints. -/
private theorem tent_endpoints (s : unitInterval) :
    (WithLp.toLp 2 ![2 * (0 : ℝ) - 1, (s : ℝ) * (1 - |2 * (0 : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![-1, 0, 0] ∧
      (WithLp.toLp 2 ![2 * (1 : ℝ) - 1, (s : ℝ) * (1 - |2 * (1 : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![1, 0, 0] := by
  have ha0 : |(2 : ℝ) * 0 - 1| = 1 := by norm_num
  have ha1 : |(2 : ℝ) * 1 - 1| = 1 := by norm_num
  refine ⟨?_, ?_⟩
  · refine toLp3_eq ?_ ?_ rfl
    · norm_num
    · rw [ha0]
      ring
  · refine toLp3_eq ?_ ?_ rfl
    · norm_num
    · rw [ha1]
      ring

/-- Positive slices have positive strong clearance. -/
private theorem slice_strong
    {γ : Path (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![1, 0, 0])} (α : ℝ) (hα : 0 < α)
    (heq : ∀ t : unitInterval, γ t =
      (WithLp.toLp 2 ![2 * (t : ℝ) - 1, α * (1 - |2 * (t : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3))) :
    StrongClearance boundaryContactFree
      ((α ^ 2 / (1 + α ^ 2)) / (4 * (1 + α ^ 2 / (1 + α ^ 2)))) γ := by
  set q : ℝ := α ^ 2 / (1 + α ^ 2) with hq
  have hα2 : (0 : ℝ) < α ^ 2 := pow_pos hα 2
  have hden : (0 : ℝ) < 1 + α ^ 2 := by linarith [hα2]
  have hqpos : 0 < q := by rw [hq]; exact div_pos hα2 hden
  have h1q : (0 : ℝ) < 1 + q := by linarith [hqpos]
  set r : ℝ := q / (4 * (1 + q)) with hr
  have hD : (0 : ℝ) < 4 * (1 + q) := mul_pos (by norm_num) h1q
  have hrpos : 0 < r := by rw [hr]; exact div_pos hqpos hD
  have hD2 : (0 : ℝ) < (4 * (1 + q)) ^ 2 := pow_pos hD 2
  have hkey : (1 + r) ^ 2 ≤ 1 + q := by
    have hDne : 4 * (1 + q) ≠ 0 := ne_of_gt hD
    have hrr : 1 + r = (4 * (1 + q) + q) / (4 * (1 + q)) := by
      rw [hr]
      field_simp
    rw [hrr, div_pow, div_le_iff₀ hD2]
    nlinarith [hqpos, sq_nonneg q, mul_nonneg hqpos.le (sq_nonneg q)]
  have h1rnn : (0 : ℝ) ≤ 1 + r := by linarith [hrpos]
  intro t
  refine ⟨?_, ?_⟩
  · rw [heq t]
    exact slice_mem_free _ _
  · intro p hp
    rw [Metric.mem_closedBall] at hp
    simp only [boundaryContactFree, Set.mem_compl_iff, Set.mem_union, Metric.mem_ball,
      not_or, not_lt]
    have hWt : q ≤ (2 * (t : ℝ) - 1) ^ 2 + (α * (1 - |2 * (t : ℝ) - 1|)) ^ 2 := by
      rw [hq]
      exact tent_lb _ _
    have key : ∀ c : EuclideanSpace ℝ (Fin 3),
        dist (γ t) c ^ 2 =
            (2 * (t : ℝ) - 1) ^ 2 + (α * (1 - |2 * (t : ℝ) - 1|)) ^ 2 + 1 →
        1 ≤ dist p c := by
      intro c hc
      have h1r : (1 + r) ^ 2 ≤ dist (γ t) c ^ 2 := by
        rw [hc]
        linarith [hkey, hWt]
      have hab := abs_le_of_sq_le_sq h1r dist_nonneg
      rw [abs_of_nonneg h1rnn] at hab
      have htri := dist_triangle c p (γ t)
      have hcomm1 : dist c (γ t) = dist (γ t) c := dist_comm _ _
      have hcomm2 : dist p c = dist c p := dist_comm _ _
      rw [hcomm2]
      linarith [htri, hp, hab, hcomm1]
    refine ⟨key _ ?_, key _ ?_⟩
    · rw [heq t, distSq_toLp3]
      ring
    · rw [heq t, distSq_toLp3]
      ring

/-- Slices are BV paths. -/
private theorem slice_isBV
    {γ : Path (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![1, 0, 0])} (α : ℝ)
    (heq : ∀ t : unitInterval, γ t =
      (WithLp.toLp 2 ![2 * (t : ℝ) - 1, α * (1 - |2 * (t : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3))) :
    IsBVPath γ := by
  set K : ℝ≥0 := ⟨2 * (1 + |α|), by positivity⟩ with hK
  have hlip : LipschitzOnWith K γ.extend (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy
    have e1x : γ.extend x =
        (WithLp.toLp 2 ![2 * x - 1, α * (1 - |2 * x - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [Path.extend_apply γ hx]
      exact heq ⟨x, hx⟩
    have e1y : γ.extend y =
        (WithLp.toLp 2 ![2 * y - 1, α * (1 - |2 * y - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [Path.extend_apply γ hy]
      exact heq ⟨y, hy⟩
    have hdiff : γ.extend x - γ.extend y =
        (WithLp.toLp 2 ![(2 * x - 1) - (2 * y - 1),
          α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [e1x, e1y, toLp3_sub]
      apply toLp3_eq <;> ring
    have hnorm : ‖γ.extend x - γ.extend y‖ ≤ (K : ℝ) * dist x y := by
      rw [hdiff]
      have hle := norm_toLp_le ((2 * x - 1) - (2 * y - 1))
        (α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|))
      have h1 := lip_line x y
      have h2 := lip_tent α x y
      have hKval : (K : ℝ) = 2 * (1 + |α|) := rfl
      rw [Real.dist_eq, hKval]
      nlinarith [hle, h1, h2, abs_nonneg (x - y), abs_nonneg α,
        mul_nonneg (abs_nonneg α) (abs_nonneg (x - y))]
    rw [edist_dist, dist_eq_norm, edist_dist]
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.2
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hcomp := LipschitzOnWith.comp_eVariationOn_le hlip (Set.mapsTo_id _)
  rw [Function.comp_id, eVariationOn_id_Icc] at hcomp
  have hlt : (↑K : ℝ≥0∞) * ENNReal.ofReal (1 - 0) < ⊤ := by
    rw [sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.coe_lt_top
  exact ne_of_lt (lt_of_le_of_lt hcomp hlt)

/-- The integral part of `bvDist` vanishes with `α`. -/
private theorem slice_lint_le
    {γ : Path (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![1, 0, 0])} (α : ℝ) (hα : 0 ≤ α)
    (heq : ∀ t : unitInterval, γ t =
      (WithLp.toLp 2 ![2 * (t : ℝ) - 1, α * (1 - |2 * (t : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3))) :
    (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖γ.extend t - boundaryContactPath.extend t‖ₑ) ≤
      ENNReal.ofReal α := by
  have hconst : (∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal α) = ENNReal.ofReal α := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul hα, mul_one]
  rw [← hconst]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖γ.extend t - boundaryContactPath.extend t‖ₑ ≤ ENNReal.ofReal α
  have e1 : γ.extend t =
      (WithLp.toLp 2 ![2 * t - 1, α * (1 - |2 * t - 1|), 0] :
        EuclideanSpace ℝ (Fin 3)) := by
    rw [Path.extend_apply γ ht]
    exact heq ⟨t, ht⟩
  have e2 : boundaryContactPath.extend t =
      (WithLp.toLp 2 ![2 * t - 1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [Path.extend_apply _ ht]
    exact seg_pt ⟨t, ht⟩
  have hdiff : γ.extend t - boundaryContactPath.extend t =
      (WithLp.toLp 2 ![0, α * (1 - |2 * t - 1|), 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [e1, e2, toLp3_sub]
    apply toLp3_eq <;> ring
  have hab1 : |2 * t - 1| ≤ 1 := by
    obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
    rw [abs_le]
    constructor <;> linarith
  have hψ0 : (0 : ℝ) ≤ 1 - |2 * t - 1| := by linarith [hab1]
  have hM : (0 : ℝ) ≤ α * (1 - |2 * t - 1|) := mul_nonneg hα hψ0
  have hsq : ‖(WithLp.toLp 2 ![0, α * (1 - |2 * t - 1|), 0] :
      EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (α * (1 - |2 * t - 1|)) ^ 2 := by
    rw [normSq_toLp3]
    ring
  have h1 : |‖(WithLp.toLp 2 ![0, α * (1 - |2 * t - 1|), 0] :
      EuclideanSpace ℝ (Fin 3))‖| ≤ |α * (1 - |2 * t - 1|)| :=
    sq_le_sq.mp (le_of_eq hsq)
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM] at h1
  have hMα : α * (1 - |2 * t - 1|) ≤ α := by
    have hψ1 : 1 - |2 * t - 1| ≤ 1 := by linarith [abs_nonneg (2 * t - 1)]
    calc α * (1 - |2 * t - 1|) ≤ α * 1 := mul_le_mul_of_nonneg_left hψ1 hα
      _ = α := mul_one α
  have hnorm : ‖(WithLp.toLp 2 ![0, α * (1 - |2 * t - 1|), 0] :
      EuclideanSpace ℝ (Fin 3))‖ ≤ α := h1.trans hMα
  rw [hdiff]
  simpa using ENNReal.ofReal_le_ofReal hnorm

/-- The variation part of `bvDist` vanishes with `α`. -/
private theorem slice_var_le
    {γ : Path (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![1, 0, 0])} (α : ℝ) (hα : 0 ≤ α)
    (heq : ∀ t : unitInterval, γ t =
      (WithLp.toLp 2 ![2 * (t : ℝ) - 1, α * (1 - |2 * (t : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3))) :
    eVariationOn (fun t : ℝ => γ.extend t - boundaryContactPath.extend t)
        (Set.Icc 0 1) ≤ ENNReal.ofReal (2 * α) := by
  set K : ℝ≥0 := ⟨2 * α, mul_nonneg (by norm_num) hα⟩ with hK
  have hlip : LipschitzOnWith K (fun t : ℝ => γ.extend t - boundaryContactPath.extend t)
      (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy
    have e1x : γ.extend x =
        (WithLp.toLp 2 ![2 * x - 1, α * (1 - |2 * x - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [Path.extend_apply γ hx]
      exact heq ⟨x, hx⟩
    have e1y : γ.extend y =
        (WithLp.toLp 2 ![2 * y - 1, α * (1 - |2 * y - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [Path.extend_apply γ hy]
      exact heq ⟨y, hy⟩
    have e2x : boundaryContactPath.extend x =
        (WithLp.toLp 2 ![2 * x - 1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      rw [Path.extend_apply _ hx]
      exact seg_pt ⟨x, hx⟩
    have e2y : boundaryContactPath.extend y =
        (WithLp.toLp 2 ![2 * y - 1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      rw [Path.extend_apply _ hy]
      exact seg_pt ⟨y, hy⟩
    have hdiff : (γ.extend x - boundaryContactPath.extend x) -
          (γ.extend y - boundaryContactPath.extend y) =
        (WithLp.toLp 2 ![0, α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
      rw [e1x, e2x, e1y, e2y, toLp3_sub, toLp3_sub, toLp3_sub]
      apply toLp3_eq <;> ring
    have hN : ‖(γ.extend x - boundaryContactPath.extend x) -
        (γ.extend y - boundaryContactPath.extend y)‖ =
        |α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|)| := by
      rw [hdiff]
      exact norm_toLp010 _
    have hpair := lip_tent α x y
    rw [abs_of_nonneg hα] at hpair
    have hfin : |α * (1 - |2 * x - 1|) - α * (1 - |2 * y - 1|)| ≤ (K : ℝ) * dist x y := by
      have hKval : (K : ℝ) = 2 * α := rfl
      rw [Real.dist_eq, hKval]
      have heq2 : α * (2 * |x - y|) = 2 * α * |x - y| := by ring
      rw [← heq2]
      exact hpair
    have hnorm : ‖(γ.extend x - boundaryContactPath.extend x) -
        (γ.extend y - boundaryContactPath.extend y)‖ ≤ (K : ℝ) * dist x y := by
      rw [hN]
      exact hfin
    rw [edist_dist, dist_eq_norm]
    change ENNReal.ofReal ‖(γ.extend x - boundaryContactPath.extend x) -
      (γ.extend y - boundaryContactPath.extend y)‖ ≤ (K : ℝ≥0∞) * edist x y
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.2
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hcomp := LipschitzOnWith.comp_eVariationOn_le hlip (Set.mapsTo_id _)
  rw [Function.comp_id, eVariationOn_id_Icc] at hcomp
  have hK1 : (↑K : ℝ≥0∞) * ENNReal.ofReal (1 - 0) = ENNReal.ofReal (2 * α) := by
    rw [sub_zero, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [hK1] at hcomp
  exact hcomp

/-- The boundary-contact path has weak clearance for some positive radius but no positive
strong clearance. -/
theorem test_boundaryContact_weakClearance :
    (∃ δ > 0, WeakClearance boundaryContactFree δ boundaryContactPath) ∧
      ¬ ∃ δ > 0, StrongClearance boundaryContactFree δ boundaryContactPath := by
  have hweak : ∃ δ > 0, WeakClearance boundaryContactFree δ boundaryContactPath := by
    set F₁ : Path (WithLp.toLp 2 ![-1, 0, 0] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![1, 0, 0]) :=
      Path.mk ⟨(fun t : unitInterval => (WithLp.toLp 2 ![2 * (t : ℝ) - 1,
        ((1 : unitInterval) : ℝ) * (1 - |2 * (t : ℝ) - 1|), 0] :
        EuclideanSpace ℝ (Fin 3))), tent_slice_cont 1⟩
        (tent_endpoints 1).1 (tent_endpoints 1).2
    set H : Path.Homotopy boundaryContactPath F₁ :=
      ContinuousMap.HomotopyWith.mk
        (ContinuousMap.Homotopy.mk ⟨(fun p : unitInterval × unitInterval =>
          (WithLp.toLp 2 ![2 * (p.2:ℝ) - 1, (p.1:ℝ) * (1 - |2 * (p.2:ℝ) - 1|), 0] :
            EuclideanSpace ℝ (Fin 3))), tent_cont⟩
          (fun t => tent_zero t) (fun t => rfl))
        (fun s x hx => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · exact ((tent_endpoints s).1.trans (Path.source boundaryContactPath).symm)
          · exact ((tent_endpoints s).2.trans (Path.target boundaryContactPath).symm))
    have heval : ∀ (α : unitInterval) (t : unitInterval), (H.eval α) t =
        (WithLp.toLp 2 ![2 * (t : ℝ) - 1, (α : ℝ) * (1 - |2 * (t : ℝ) - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) := fun α t => rfl
    have heval1 : ∀ t : unitInterval, F₁ t =
        (WithLp.toLp 2 ![2 * (t : ℝ) - 1, ((1 : unitInterval) : ℝ) * (1 - |2 * (t : ℝ) - 1|),
          0] : EuclideanSpace ℝ (Fin 3)) := fun t => rfl
    refine ⟨1 / 12, by norm_num, F₁, H, ?_, ?_, ?_, ?_⟩
    · have h12 : ((1 : ℝ) ^ 2 / (1 + 1 ^ 2)) / (4 * (1 + 1 ^ 2 / (1 + 1 ^ 2))) = 1 / 12 := by
        norm_num
      rw [← h12]
      exact slice_strong 1 one_pos heval1
    · intro α
      refine ⟨?_, ?_⟩
      · exact slice_isBV (α : ℝ) (heval α)
      · intro t
        change (WithLp.toLp 2 ![2 * (t : ℝ) - 1, (α : ℝ) * (1 - |2 * (t : ℝ) - 1|), 0] :
          EuclideanSpace ℝ (Fin 3)) ∈ boundaryContactFree
        exact slice_mem_free _ _
    · intro α hαpos
      have hα0 : (0 : ℝ) < (α : ℝ) := hαpos
      refine ⟨(((α : ℝ) ^ 2 / (1 + (α : ℝ) ^ 2)) /
        (4 * (1 + (α : ℝ) ^ 2 / (1 + (α : ℝ) ^ 2)))), ?_, ?_⟩
      · have hα2 : (0 : ℝ) < (α : ℝ) ^ 2 := pow_pos hα0 2
        have hden : (0 : ℝ) < 1 + (α : ℝ) ^ 2 := by linarith [hα2]
        have hq : (0 : ℝ) < (α : ℝ) ^ 2 / (1 + (α : ℝ) ^ 2) := div_pos hα2 hden
        have h1q : (0 : ℝ) < 1 + (α : ℝ) ^ 2 / (1 + (α : ℝ) ^ 2) := by linarith [hq]
        exact div_pos hq (mul_pos (by norm_num) h1q)
      · exact slice_strong (α : ℝ) hα0 (heval α)
    · have hle : ∀ α : unitInterval,
          bvDist (H.eval α) boundaryContactPath ≤ ENNReal.ofReal (3 * (α : ℝ)) := by
        intro α
        have hα0 : (0 : ℝ) ≤ (α : ℝ) := (Set.mem_Icc.mp α.2).1
        have h1 : (∫⁻ t in Set.Icc (0 : ℝ) 1,
            ‖(H.eval α).extend t - boundaryContactPath.extend t‖ₑ) ≤
            ENNReal.ofReal (α : ℝ) := slice_lint_le (α : ℝ) hα0 (heval α)
        have h2 : eVariationOn (fun t : ℝ => (H.eval α).extend t -
            boundaryContactPath.extend t) (Set.Icc 0 1) ≤ ENNReal.ofReal (2 * (α : ℝ)) :=
          slice_var_le (α : ℝ) hα0 (heval α)
        have hbv : bvDist (H.eval α) boundaryContactPath =
            (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖(H.eval α).extend t - boundaryContactPath.extend t‖ₑ) +
            eVariationOn (fun t : ℝ => (H.eval α).extend t - boundaryContactPath.extend t)
              (Set.Icc 0 1) := rfl
        rw [hbv]
        have h3 : ENNReal.ofReal (α : ℝ) + ENNReal.ofReal (2 * (α : ℝ)) =
            ENNReal.ofReal (3 * (α : ℝ)) := by
          rw [← ENNReal.ofReal_add hα0 (mul_nonneg (by norm_num) hα0)]
          congr 1
          ring
        rw [← h3]
        exact add_le_add h1 h2
      have htop : Tendsto (fun α : unitInterval => ENNReal.ofReal (3 * (α : ℝ))) (𝓝 0)
          (𝓝 0) := by
        have hcont : Continuous (fun α : unitInterval => ENNReal.ofReal (3 * (α : ℝ))) :=
          ENNReal.continuous_ofReal.comp (continuous_subtype_val.const_mul 3)
        have ht := hcont.tendsto (0 : unitInterval)
        simpa using ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
        (fun α => bot_le) hle
  have hnostrong :
      ¬ ∃ δ > 0, StrongClearance boundaryContactFree δ boundaryContactPath := by
    intro hex
    obtain ⟨δ, hδpos, hδ⟩ := hex
    have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num [Set.mem_Icc]
    have hpt : boundaryContactPath ⟨1 / 2, h12⟩ = (0 : EuclideanSpace ℝ (Fin 3)) := by
      rw [seg_pt]
      have hcoe : (↑(⟨1 / 2, h12⟩ : unitInterval) : ℝ) = 1 / 2 := rfl
      rw [hcoe]
      have hzero : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
      rw [hzero]
      exact toLp3_zero.symm
    obtain ⟨_, hsub⟩ := hδ ⟨1 / 2, h12⟩
    rw [hpt] at hsub
    have hδ1 : (0 : ℝ) < 1 + δ := by linarith [hδpos]
    set s : ℝ := δ / (1 + δ) with hs
    have hspos : 0 < s := by rw [hs]; exact div_pos hδpos hδ1
    have hsle : s ≤ δ := by
      rw [hs, div_le_iff₀ hδ1]
      nlinarith [sq_nonneg δ]
    have hnorm : ‖(WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3))‖ = s := by
      have hsqw : ‖(WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = s ^ 2 := by
        rw [normSq_toLp3]
        ring
      have h1 := sq_le_sq.mp (le_of_eq hsqw)
      have h2 := sq_le_sq.mp (le_of_eq hsqw.symm)
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hspos.le] at h1 h2
      exact le_antisymm h1 h2
    have hmem_ball : (WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.closedBall 0 δ := by
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
      exact hsle
    have hs1 : s < 1 := by
      rw [hs, div_lt_iff₀ hδ1]
      linarith [hδpos]
    have hdist2 : dist (WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![0, 0, 1]) ^ 2 = (s - 1) ^ 2 := by
      rw [distSq_toLp3]
      ring
    have hdist : dist (WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 ![0, 0, 1]) = 1 - s := by
      have h1 := sq_le_sq.mp (le_of_eq hdist2)
      have h2 := sq_le_sq.mp (le_of_eq hdist2.symm)
      rw [abs_of_nonneg dist_nonneg] at h1 h2
      have hs1' : s - 1 ≤ 0 := by linarith [hs1]
      rw [abs_of_nonpos hs1'] at h1 h2
      have hde : dist (WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3))
          (WithLp.toLp 2 ![0, 0, 1]) = -(s - 1) := le_antisymm h1 h2
      have h3 : -(s - 1) = 1 - s := by ring
      rw [hde, h3]
    have hin : (WithLp.toLp 2 ![0, 0, s] : EuclideanSpace ℝ (Fin 3)) ∈
        Metric.ball (WithLp.toLp 2 ![0, 0, 1]) 1 := by
      rw [Metric.mem_ball, hdist]
      linarith [hspos]
    have hF := hsub hmem_ball
    simp only [boundaryContactFree, Set.mem_compl_iff, Set.mem_union, not_or] at hF
    exact (hF.1 hin).elim
  exact ⟨hweak, hnostrong⟩

/-- Endpoint fixing matters: the constant path at the boundary point `0` of `[0, ∞)` has no
weak clearance, since the strongly clear end of an endpoint-fixed homotopy still starts at
`0`, whose closed balls leave `[0, ∞)`. -/
theorem test_not_weakClearance_boundary_endpoint :
    ¬ ∃ δ > 0, WeakClearance (Set.Ici (0 : ℝ)) δ (Path.refl (0 : ℝ)) := by
  rintro ⟨δ, hδ, σ', _, hσ', _⟩
  have hsub : Metric.closedBall (σ' 0) δ ⊆ Set.Ici (0 : ℝ) := (hσ' 0).2
  rw [Path.source σ'] at hsub
  have hmem : -δ ∈ Metric.closedBall (0 : ℝ) δ := by
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ, le_refl]
  have hle : (0 : ℝ) ≤ -δ := hsub hmem
  linarith

/-- The source-agreement interface, attainment included, is inhabited: the zero-edge graph at
a single goal vertex, with length cost and the constant path as the source solution class.
This toy witness only shows nonvacuity; it does not discharge the interface for a concrete
cost on planner graphs. -/
theorem test_graphSourceAgreement_refl :
    GraphSourceAgreement (fun σ => pathLength σ) [(0 : ℝ)] [] 0 {0} {⟨0, Path.refl 0⟩} := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hvV _ k p
    obtain rfl : v = 0 := List.mem_singleton.mp hvV
    cases p with
    | refl =>
      rw [PPath.realize_refl]
      exact Set.mem_singleton _
    | step _ hmem =>
      exact (List.not_mem_nil hmem).elim
  · intro s hs
    obtain rfl : s = ⟨0, Path.refl 0⟩ := Set.mem_singleton_iff.mp hs
    refine ⟨0, List.mem_singleton.mpr rfl, Set.mem_singleton 0, 0, PPath.refl 0, ?_⟩
    exact le_of_eq (congrArg pathLength (PPath.realize_refl (0 : ℝ)))
  · intro _
    refine ⟨0, List.mem_singleton.mpr rfl, Set.mem_singleton 0, 0, PPath.refl 0, ?_⟩
    rw [PPath.realize_refl, iInf_singleton]

/-- Graph success fails (no edges, start outside the terminal set), so the source class is
empty; the attainment field holds only because it is guarded by graph success. -/
theorem test_graphSourceAgreement_no_success :
    GraphSourceAgreement (fun σ => pathLength σ) [(0 : ℝ)] [] 0 {1} ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hvV hvT
    obtain rfl : v = 0 := List.mem_singleton.mp hvV
    exact absurd hvT (by norm_num)
  · intro s hs
    exact absurd hs (Set.notMem_empty s)
  · rintro ⟨v, hvV, hvT, -⟩
    obtain rfl : v = 0 := List.mem_singleton.mp hvV
    exact absurd hvT (by norm_num)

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

/-- A path is at least as long as the distance of its endpoints. -/
private theorem edist_le_pathLength_of {x y : ℝ} (γ : Path x y) :
    edist x y ≤ pathLength γ := by
  have h := eVariationOn.edist_le γ.extend
    (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rwa [Path.extend_zero, Path.extend_one] at h

/-- With the link accepted, the native sPRM best cost is the segment
length `1`. -/
theorem test_sprmBestCost_line :
    sprmBestCost (lineOracles true) 0 {1} 1 (fun _ => (1 : ℝ)) = 1 := by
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
  unfold sprmBestCost graphBestCost
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le (1 : ℝ) ?_
    refine iInf_le_of_le h1V ?_
    refine iInf_le_of_le rfl ?_
    refine iInf_le_of_le 1 ?_
    refine iInf_le_of_le (PPath.step (PPath.refl 0) h01E) ?_
    show pathLength ((Path.refl (0 : ℝ)).trans (Path.segment 0 1)) ≤ 1
    rw [pathLength_trans, pathLength_refl, pathLength_segment, edist_dist,
      Real.dist_eq, zero_sub, abs_neg, abs_one, ENNReal.ofReal_one, zero_add]
  · refine le_iInf fun v => le_iInf fun hvV => le_iInf fun hvT =>
      le_iInf fun k => le_iInf fun p => ?_
    have hv1 : v = 1 := hvT
    subst hv1
    have h := edist_le_pathLength_of p.realize
    have he : edist (0 : ℝ) (1 : ℝ) = 1 := by
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one,
        ENNReal.ofReal_one]
    rw [he] at h
    exact h

/-- With the link rejected, the native sPRM best cost is `⊤`. -/
theorem test_sprmBestCost_line_rejected :
    sprmBestCost (lineOracles false) 0 {1} 1 (fun _ => (1 : ℝ)) = ⊤ := by
  unfold sprmBestCost graphBestCost
  simp only [iInf_eq_top]
  intro v hvV hvT k p
  cases p with
  | refl =>
    have h01 : (0 : ℝ) ≠ 1 := by norm_num
    exact (h01 hvT).elim
  | step _ hmem =>
    simp only [sprmEdges, withReversals, List.mem_append] at hmem
    cases hmem with
    | inl h =>
      have h3 := lineEdge_fwd_mem _ _ _ _ h
      have hE := of_decide_eq_true h3.2.2
      exact (Bool.false_ne_true hE.2.2.2.1).elim
    | inr h =>
      rw [List.mem_map] at h
      obtain ⟨x, hx, -⟩ := h
      obtain ⟨a, b⟩ := x
      have h3 := lineEdge_fwd_mem _ _ _ _ hx
      have hE := of_decide_eq_true h3.2.2
      exact (Bool.false_ne_true hE.2.2.2.1).elim

/-- The unit-interval problem on the line with everything free. -/
def unitProblem : PathProblem ℝ where
  free := Set.univ
  qI := 0
  qG := 1
  qI_mem := Set.mem_univ 0
  qG_mem := Set.mem_univ 1

/-- Its robust optimum is `1`. -/
theorem test_unitProblem_robustOptimum : unitProblem.robustOptimum = 1 := by
  unfold PathProblem.robustOptimum
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le (Path.segment (0 : ℝ) 1) ?_
    refine iInf_le_of_le ⟨1, one_pos, fun x _ => Set.mem_univ x⟩ ?_
    show pathLength (Path.segment (0 : ℝ) 1) ≤ 1
    rw [pathLength_segment, edist_dist, Real.dist_eq, zero_sub, abs_neg,
      abs_one, ENNReal.ofReal_one]
  · refine le_iInf fun γ => le_iInf fun _ => ?_
    have h := edist_le_pathLength_of γ
    have heq : edist unitProblem.qI unitProblem.qG = 1 := by
      show edist (0 : ℝ) (1 : ℝ) = 1
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_one,
        ENNReal.ofReal_one]
    rw [heq] at h
    exact h

/-- A deterministic cost exactly at `(1 + ε)` times the optimum passes
the fixed-`ε` predicate: the threshold is non-strict. -/
theorem test_solovey_at_threshold :
    SoloveyOptimalInProb unitProblem (Measure.dirac ())
      (fun _ _ => ENNReal.ofReal (3 / 2)) (1 / 2) := by
  have hthr : ENNReal.ofReal (1 + (1 / 2 : ℝ)) * unitProblem.robustOptimum
      = ENNReal.ofReal (3 / 2) := by
    rw [test_unitProblem_robustOptimum, mul_one]
    congr 1
    norm_num
  have hset : ∀ N : ℕ, {ω : Unit | (fun _ _ => ENNReal.ofReal (3 / 2)) N ω
      ≤ ENNReal.ofReal (1 + 1 / 2) * unitProblem.robustOptimum} = Set.univ := by
    intro N
    rw [hthr]
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_rfl
  have hfun : (fun N : ℕ => Measure.dirac ()
      {ω | (fun _ _ => ENNReal.ofReal (3 / 2)) N ω
        ≤ ENNReal.ofReal (1 + 1 / 2) * unitProblem.robustOptimum})
      = fun _ => 1 := by
    funext N
    rw [hset N]
    exact measure_univ
  refine ⟨inferInstance, by norm_num, by norm_num, ?_, ?_⟩
  · rw [test_unitProblem_robustOptimum]
    exact ENNReal.one_lt_top
  · rw [hfun]
    exact tendsto_const_nhds

/-- A zero deterministic cost also passes: the predicate has no lower
bound. -/
theorem test_solovey_zero :
    SoloveyOptimalInProb unitProblem (Measure.dirac ())
      (fun _ _ => 0) (1 / 2) := by
  have hset : ∀ N : ℕ, {ω : Unit | (fun _ _ => (0 : ℝ≥0∞)) N ω
      ≤ ENNReal.ofReal (1 + 1 / 2) * unitProblem.robustOptimum} = Set.univ := by
    intro N
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact zero_le
  have hfun : (fun N : ℕ => Measure.dirac ()
      {ω | (fun _ _ => (0 : ℝ≥0∞)) N ω
        ≤ ENNReal.ofReal (1 + 1 / 2) * unitProblem.robustOptimum})
      = fun _ => 1 := by
    funext N
    rw [hset N]
    exact measure_univ
  refine ⟨inferInstance, by norm_num, by norm_num, ?_, ?_⟩
  · rw [test_unitProblem_robustOptimum]
    exact ENNReal.one_lt_top
  · rw [hfun]
    exact tendsto_const_nhds

/-- `ε = 1` is outside the predicate's range. -/
theorem test_not_solovey_eps_one :
    ¬ SoloveyOptimalInProb unitProblem (Measure.dirac ())
      (fun _ _ => 0) 1 := by
  rintro ⟨-, -, hlt, -, -⟩
  exact lt_irrefl 1 hlt

end Cslib.Planning.MotionPlanning.SamplingPlanners
