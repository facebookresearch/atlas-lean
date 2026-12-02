/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.CausalIdentification
import Mathlib.Topology.Sion

/-!
# Linear ν-support vector regression

Rows of the design are observations and columns are predictors. The intercept is unpenalized.
Eliminating the two one-sided slacks gives the ε-insensitive loss. Compact sublevels give
existence for arbitrary data when `G`, `C` and `ν` are positive. Strict convexity ensures uniqueness
only of the slope vector; the dual multipliers recover this vector as a signed sum of design rows.

Schölkopf, Smola, Williamson and Bartlett, “New support vector algorithms”,
Neural Computation 12 (2000), 1207–1245, doi:10.1162/089976600300015565. The primal is
(2.1)–(2.4), p. 1210; the linear-kernel dual is (2.11)–(2.14), p. 1212. Here the first slack
and multiplier correspond to observed minus predicted response (the paper’s starred variables).
-/

@[expose] public section

namespace Cslib.MachineLearning.NuSVR

open Matrix Finset Set

noncomputable section

/-- A fit `(w, b, ε) ∈ ℝᴷ × ℝ × ℝ`: slopes, unpenalized intercept and tube half-width.
The type itself does not impose `ε ≥ 0`. -/
abbrev Fit (K : ℕ) := (Fin K → ℝ) × ℝ × ℝ

/-- A primal point `((w, b, ε), u, v) ∈ Fit K × ℝᴳ × ℝᴳ`. The slacks `u` and `v`
correspond to positive and negative residuals, respectively; feasibility is separate. -/
abbrev PrimalPoint (G K : ℕ) := Fit K × (Fin G → ℝ) × (Fin G → ℝ)

variable {G K : ℕ}

/-- The signed residual `r_g = m_g − (B w)_g − b`, for a design with observations in rows. -/
def residual (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (x : Fit K) (g : Fin G) : ℝ :=
  m g - (B *ᵥ x.1) g - x.2.1

/-- The ε-insensitive loss `L(r, ε) = max(|r| − ε, 0)`, defined for all real `r, ε`. -/
def tubeLoss (r ε : ℝ) : ℝ := max (|r| - ε) 0

/-- The slope penalty `P(w) = (∑ k, w_k²) / 2`; neither intercept nor width is penalized. -/
def penalty (w : Fin K → ℝ) : ℝ := (∑ k, w k ^ 2) / 2

/-- The primal objective `P(w) + Cνε + (C/G) ∑ g, (u_g + v_g)` at `((w,b,ε),u,v)`,
with `P(w) = (∑ k, w_k²)/2`. For `G = 0`, `C/0 = 0` in Lean and the slack sum is empty.
Schölkopf et al. (2000), (2.1), p. 1210. -/
def primalObjective (C ν : ℝ) (z : PrimalPoint G K) : ℝ :=
  penalty z.1.1 + C * ν * z.1.2.2 + C / G * ∑ g, (z.2.1 g + z.2.2 g)

/-- The set of `((w,b,ε),u,v)` with `ε ≥ 0` and, for each row `g`, `u_g, v_g ≥ 0`,
`r_g ≤ ε + u_g` and `−r_g ≤ ε + v_g`, where `r_g = m_g − (B w)_g − b`.
Schölkopf et al. (2000), (2.2)–(2.4), p. 1210. -/
def feasible (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) : Set (PrimalPoint G K) :=
  {z | 0 ≤ z.1.2.2 ∧ ∀ g, 0 ≤ z.2.1 g ∧ 0 ≤ z.2.2 g ∧
    residual B m z.1 g ≤ z.1.2.2 + z.2.1 g ∧ -residual B m z.1 g ≤ z.1.2.2 + z.2.2 g}

/-- The total function `F(w,b,ε) = P(w) + Cνε + (C/G) ∑ g, max(|m_g − (B w)_g − b| − ε, 0)`,
where `P(w) = (∑ k, w_k²)/2`. It is minimized over `ε ≥ 0`, not restricted to that domain
as a function; at `G = 0` the data term is zero. -/
def reducedObjective (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C ν : ℝ) (x : Fit K) : ℝ :=
  penalty x.1 + C * ν * x.2.2 + C / G * ∑ g, tubeLoss (residual B m x g) x.2.2

/-- Lift `x = (w,b,ε)` to `(x, u, v)` with `u_g = max(r_g − ε, 0)` and
`v_g = max(−r_g − ε, 0)`, where `r_g = m_g − (B w)_g − b`. -/
def withSlacks (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (x : Fit K) : PrimalPoint G K :=
  (x, fun g ↦ max (residual B m x g - x.2.2) 0, fun g ↦ max (-residual B m x g - x.2.2) 0)

/-- For every residual `r` and `ε ≥ 0`, `max(|r| − ε, 0)` equals
`max(r − ε, 0) + max(−r − ε, 0)`. -/
theorem tubeLoss_eq_slacks (r : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    tubeLoss r ε = max (r - ε) 0 + max (-r - ε) 0 := by
  rcases le_total 0 r with hr | hr
  · simp [tubeLoss, abs_of_nonneg hr, max_eq_right (show -r - ε ≤ 0 by linarith)]
  · simp [tubeLoss, abs_of_nonpos hr, max_eq_right (show r - ε ≤ 0 by linarith)]

/-- For any design and response, if the fit has `ε ≥ 0`, its two minimal slacks
`max(r_g − ε, 0)` and `max(−r_g − ε, 0)` make it primal feasible. -/
theorem withSlacks_mem (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) {x : Fit K} (hx : 0 ≤ x.2.2) :
    withSlacks B m x ∈ feasible B m := by
  refine ⟨hx, fun g ↦ ⟨le_max_right .., le_max_right .., ?_, ?_⟩⟩ <;>
    apply sub_le_iff_le_add'.mp <;> exact le_max_left ..

/-- If a fit has `ε ≥ 0`, its primal objective with the two minimal slacks equals
its reduced objective, for any real `C` and `ν`. -/
theorem primalObjective_withSlacks (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C ν : ℝ)
    {x : Fit K} (hx : 0 ≤ x.2.2) : primalObjective C ν (withSlacks B m x) =
      reducedObjective B m C ν x := by
  simp [primalObjective, reducedObjective, withSlacks, tubeLoss_eq_slacks _ hx]

/-- If `C ≥ 0` and `z` is primal feasible, the reduced objective at its fit
is at most the primal objective at `z`, for any real `ν`. -/
theorem reducedObjective_le_primalObjective {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (ν : ℝ) {z : PrimalPoint G K} (hz : z ∈ feasible B m) :
    reducedObjective B m C ν z.1 ≤ primalObjective C ν z := by
  unfold reducedObjective primalObjective
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC (Nat.cast_nonneg G))
  apply sum_le_sum
  intro g _
  obtain ⟨hu, hv, hp, hn⟩ := hz.2 g
  rw [tubeLoss_eq_slacks _ hz.1]
  exact add_le_add (max_le (by linarith) hu) (max_le (by linarith) hv)

private theorem sum_mix {n : ℕ} (a b : ℝ) (u v : Fin n → ℝ) :
    (∑ i, (a * u i + b * v i)) = a * ∑ i, u i + b * ∑ i, v i := by
  rw [sum_add_distrib, mul_sum, mul_sum]

private theorem residual_mix (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (x y : Fit K)
    {a b : ℝ} (hab : a + b = 1) (g : Fin G) : residual B m (a • x + b • y) g =
      a * residual B m x g + b * residual B m y g := by
  simp only [residual, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(m g) * hab

/-- For any `B` and `m`, any feasible `x, y`, and any `a,b ≥ 0` with `a + b = 1`,
`a • x + b • y` is feasible, including both slack vectors. -/
theorem convex_feasible (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) :
    Convex ℝ (feasible B m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), fun g ↦ ?_⟩
  obtain ⟨xu, xv, xp, xn⟩ := hx.2 g
  obtain ⟨yu, yv, yp, yn⟩ := hy.2 g
  refine ⟨add_nonneg (mul_nonneg ha xu) (mul_nonneg hb yu),
    add_nonneg (mul_nonneg ha xv) (mul_nonneg hb yv), ?_, ?_⟩
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, residual_mix B m _ _ hab]
  · linarith [mul_le_mul_of_nonneg_left xp ha, mul_le_mul_of_nonneg_left yp hb]
  · linarith [mul_le_mul_of_nonneg_left xn ha, mul_le_mul_of_nonneg_left yn hb]

private theorem penalty_mix (w v : Fin K → ℝ) {a b : ℝ} (hab : a + b = 1) :
    penalty (a • w + b • v) = a * penalty w + b * penalty v - a * b * penalty (w - v) := by
  unfold penalty
  suffices h : (∑ k, (a * w k + b * v k) ^ 2) =
      a * ∑ k, w k ^ 2 + b * ∑ k, v k ^ 2 - a * b * ∑ k, (w k - v k) ^ 2 by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using
      (show (∑ k, (a * w k + b * v k) ^ 2) / 2 = _ by rw [h]; ring)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [show b = 1 - a by linarith]
  ring

private theorem penalty_nonneg (w : Fin K → ℝ) : 0 ≤ penalty w :=
  div_nonneg (sum_nonneg fun k _ ↦ sq_nonneg (w k)) (by norm_num)

private theorem penalty_sub_pos {w v : Fin K → ℝ} (hwv : w ≠ v) : 0 < penalty (w - v) := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ v k := Function.ne_iff.mp hwv
  apply div_pos _ (by norm_num)
  exact (sum_pos_iff_of_nonneg fun i _ ↦ sq_nonneg _).2
    ⟨k, mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩

private theorem primal_mix (C ν : ℝ) (x y : PrimalPoint G K) {a b : ℝ} (hab : a + b = 1) :
    primalObjective C ν (a • x + b • y) = a * primalObjective C ν x + b * primalObjective C ν y -
      a * b * penalty (x.1.1 - y.1.1) := by
  simp only [primalObjective, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, penalty_mix _ _ hab]
  have h (g : Fin G) : a * x.2.1 g + b * y.2.1 g + (a * x.2.2 g + b * y.2.2 g) =
      a * (x.2.1 g + x.2.2 g) + b * (y.2.1 g + y.2.2 g) := by ring
  simp_rw [h]
  rw [sum_mix]
  ring

/-- For all real `C, ν`, the primal objective is convex on all primal points,
without feasibility or sign constraints on those points. -/
theorem convexOn_primalObjective (C ν : ℝ) :
    ConvexOn ℝ univ (primalObjective (G := G) (K := K) C ν) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [primal_mix _ _ _ _ hab]
  exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (penalty_nonneg _))

/-- If two primal points have different slopes and `a,b > 0` with `a + b = 1`,
the objective at `a • x + b • y` is strictly less than `a` times its value at `x` plus
`b` times its value at `y`, for any real `C, ν`. -/
theorem primalObjective_mix_lt (C ν : ℝ) {x y : PrimalPoint G K} (hw : x.1.1 ≠ y.1.1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    primalObjective C ν (a • x + b • y) <
      a * primalObjective C ν x + b * primalObjective C ν y := by
  rw [primal_mix _ _ _ _ hab]
  exact sub_lt_self _ (mul_pos (mul_pos ha hb) (penalty_sub_pos hw))

/-- If `C ≥ 0` and `x` has `ε ≥ 0`, its minimal-slack lift minimizes the primal
objective over feasible points if and only if `x` minimizes the reduced objective over `ε ≥ 0`. -/
theorem isMinOn_withSlacks_iff {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    (hC : 0 ≤ C) {x : Fit K} (hx : 0 ≤ x.2.2) :
    IsMinOn (primalObjective C ν) (feasible B m) (withSlacks B m x) ↔
      IsMinOn (reducedObjective B m C ν) {y | 0 ≤ y.2.2} x := by
  constructor
  · intro h
    apply isMinOn_iff.mpr
    intro y hy
    simpa only [primalObjective_withSlacks B m C ν hx, primalObjective_withSlacks B m C ν hy]
      using isMinOn_iff.mp h _ (withSlacks_mem B m hy)
  · intro h
    apply isMinOn_iff.mpr
    intro z hz
    rw [primalObjective_withSlacks _ _ _ _ hx]
    exact (isMinOn_iff.mp h z.1 hz.1).trans (reducedObjective_le_primalObjective hC ν hz)

/-- If `C ≥ 0` and two fits each have nonnegative width and minimize the same
reduced objective over `ε ≥ 0`, their slopes agree. No rank assumption or uniqueness of the
intercept or width is needed. -/
theorem optimal_slopes_unique {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ} (hC : 0 ≤ C)
    {x y : Fit K} (hx : 0 ≤ x.2.2) (hy : 0 ≤ y.2.2)
    (hxm : IsMinOn (reducedObjective B m C ν) {z | 0 ≤ z.2.2} x)
    (hym : IsMinOn (reducedObjective B m C ν) {z | 0 ≤ z.2.2} y) : x.1 = y.1 := by
  let X := withSlacks B m x
  let Y := withSlacks B m y
  have hX : X ∈ feasible B m := withSlacks_mem _ _ hx
  have hY : Y ∈ feasible B m := withSlacks_mem _ _ hy
  have hmX := isMinOn_iff.mp ((isMinOn_withSlacks_iff hC hx).2 hxm)
  have hmY := isMinOn_iff.mp ((isMinOn_withSlacks_iff hC hy).2 hym)
  have hav : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm := hmX _ (convex_feasible B m hX hY (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hav)
  by_contra hn
  have hs := primalObjective_mix_lt C ν (x := X) (y := Y) hn (by norm_num) (by norm_num) hav
  change primalObjective C ν X ≤ _ at hm
  have hle : primalObjective C ν Y ≤ primalObjective C ν X := hmY X hX
  linarith

private theorem continuous_reducedObjective (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ)
    (C ν : ℝ) :
    Continuous (reducedObjective B m C ν) := by
  unfold reducedObjective penalty tubeLoss residual Matrix.mulVec dotProduct
  fun_prop

private theorem sublevel_bounds (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) {C ν M : ℝ}
    (hG : 0 < G) (hC : 0 < C) (hν : 0 < ν) {x : Fit K} (he : 0 ≤ x.2.2)
    (hx : reducedObjective B m C ν x ≤ M) :
    (∀ k, |x.1 k| ≤ 2 * M + 1) ∧ x.2.2 ≤ M / (C * ν) ∧
      ∀ g, |residual B m x g| ≤ M / (C / G) + M / (C * ν) := by
  let L (g : Fin G) := tubeLoss (residual B m x g) x.2.2
  have hL (g : Fin G) : 0 ≤ L g := le_max_right ..
  have hq : 0 < C / G := div_pos hC (by exact_mod_cast hG)
  have ht := mul_pos hC hν
  have hL₀ : 0 ≤ C / G * ∑ g, L g := mul_nonneg hq.le (sum_nonneg fun g _ ↦ hL g)
  have he₀ := mul_nonneg ht.le he
  have hw₀ := penalty_nonneg x.1
  change penalty x.1 + C * ν * x.2.2 + C / G * ∑ g, L g ≤ M at hx
  have he' : x.2.2 ≤ M / (C * ν) := (le_div_iff₀ ht).2 (by linarith)
  refine ⟨fun k ↦ ?_, he', fun g ↦ ?_⟩
  · have hk := single_le_sum (f := fun k ↦ x.1 k ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ k)
    unfold penalty at hx
    nlinarith [sq_abs (x.1 k), sq_nonneg (|x.1 k| - 1 / 2)]
  · have hg := single_le_sum (f := L) (fun i _ ↦ hL i) (mem_univ g)
    have hsum : (∑ i, L i) ≤ M / (C / G) := (le_div_iff₀ hq).2 (by linarith)
    have hr : |residual B m x g| - x.2.2 ≤ L g := le_max_left ..
    linarith

private theorem intercept_bound (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (x : Fit K)
    (g : Fin G)
    {W R : ℝ} (hw : ∀ k, |x.1 k| ≤ W) (hr : |residual B m x g| ≤ R) :
    |x.2.1| ≤ |m g| + (∑ k, |B g k| * W) + R := by
  have hd : |∑ k, B g k * x.1 k| ≤ ∑ k, |B g k| * W :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))
  have hb : x.2.1 = (m g - ∑ k, B g k * x.1 k) - residual B m x g := by
    unfold residual Matrix.mulVec dotProduct
    ring
  calc
    |x.2.1| = _ := congrArg abs hb
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add ((abs_sub _ _).trans (add_le_add_right hd _)) hr

/-- If `G > 0`, `C > 0` and `ν > 0`, there is a fit of nonnegative width minimizing
the reduced objective over all fits of nonnegative width, for arbitrary `B` and `m`. -/
theorem exists_optimal_fit (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (hG : 0 < G)
    {C ν : ℝ} (hC : 0 < C) (hν : 0 < ν) : ∃ x : Fit K, 0 ≤ x.2.2 ∧
      IsMinOn (reducedObjective B m C ν) {y | 0 ≤ y.2.2} x := by
  let F := reducedObjective B m C ν
  let M := F 0
  let W := 2 * M + 1
  let E := M / (C * ν)
  let j : Fin G := ⟨0, hG⟩
  let D := |m j| + (∑ k, |B j k| * W) + (M / (C / G) + E)
  let S : Set (Fit K) := {x | 0 ≤ x.2.2} ∩ {x | F x ≤ M}
  have hcont := continuous_reducedObjective B m C ν
  have hclosed : IsClosed S := (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le hcont continuous_const)
  have hbox : S ⊆ Icc ((fun _ ↦ -W), -D, 0) ((fun _ ↦ W), D, E) := by
    intro x hx
    obtain ⟨hw, he, hr⟩ := sublevel_bounds B m hG hC hν hx.1 hx.2
    have hb := abs_le.mp (intercept_bound B m x j hw (hr j))
    exact ⟨⟨fun k ↦ (abs_le.mp (hw k)).1, hb.1, hx.1⟩, ⟨fun k ↦ (abs_le.mp (hw k)).2, hb.2, he⟩⟩
  have hzero : (0 : Fit K) ∈ S := by
    change 0 ≤ (0 : ℝ) ∧ F 0 ≤ F 0
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc.of_isClosed_subset hclosed hbox).exists_isMinOn
    ⟨0, hzero⟩ hcont.continuousOn
  refine ⟨x, hx.1, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  by_cases h : F y ≤ M
  · exact isMinOn_iff.mp hm y ⟨hy, h⟩
  · exact hx.2.trans (le_of_not_ge h)

/-- A pair `(u,v) ∈ ℝᴳ × ℝᴳ` of multipliers for positive and negative residuals,
respectively. The type itself imposes no constraints. -/
abbrev Multipliers (G : ℕ) := (Fin G → ℝ) × (Fin G → ℝ)

/-- The dual constraints on `(u,v)`: `0 ≤ u_g, v_g ≤ C/G` at every row,
`∑ g, (u_g − v_g) = 0` and `∑ g, (u_g + v_g) ≤ Cν`. For `G = 0` the sums and `C/G` are zero.
Schölkopf et al. (2000), (2.12)–(2.14), p. 1212. -/
def dualFeasible (C ν : ℝ) (d : Multipliers G) : Prop :=
  (∀ g, d.1 g ∈ Icc 0 (C / G) ∧ d.2 g ∈ Icc 0 (C / G)) ∧
    (∑ g, (d.1 g - d.2 g)) = 0 ∧ (∑ g, (d.1 g + d.2 g)) ≤ C * ν

/-- The represented slope vector `(u − v)ᵀ B`, with coefficient
`∑ g, (u_g − v_g) B_gk` at predictor `k`. -/
def dualWeight (B : Matrix (Fin G) (Fin K) ℝ) (d : Multipliers G) : Fin K → ℝ :=
  (d.1 - d.2) ᵥ* B

/-- The linear-kernel dual objective `∑ g, (u_g − v_g) m_g − ½ ∑ k, ((u − v)ᵀ B)_k²`,
maximized over dual-feasible `(u,v)`. Schölkopf et al. (2000), (2.11), p. 1212. -/
def dualObjective (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (d : Multipliers G) : ℝ :=
  (∑ g, (d.1 g - d.2 g) * m g) - penalty (dualWeight B d)

private theorem weighted_residual (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (d : Multipliers G)
    (x : Fit K) : (∑ g, (d.1 g - d.2 g) * residual B m x g) =
      (∑ g, (d.1 g - d.2 g) * m g) - (∑ k, dualWeight B d k * x.1 k) -
      (∑ g, (d.1 g - d.2 g)) * x.2.1 := by
  simp only [residual, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [show (∑ g, (d.1 g - d.2 g) * (B *ᵥ x.1) g) = ∑ k, dualWeight B d k * x.1 k from
    Matrix.dotProduct_mulVec (d.1 - d.2) B x.1]

private theorem penalty_diff (w v : Fin K → ℝ) :
    penalty (w - v) = penalty w + penalty v - ∑ k, v k * w k := by
  unfold penalty
  simp only [Pi.sub_apply]
  have h (k : Fin K) : (w k - v k) ^ 2 = w k ^ 2 + v k ^ 2 - 2 * (v k * w k) := by ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- For a primal-feasible point `z` and dual-feasible `d`, the primal value minus
the dual value is at least `½ ∑ k, (w_k − (dualWeight B d)_k)²`, where `w` is the slope of `z`. -/
theorem duality_gap_ge_penalty {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    {z : PrimalPoint G K} (hz : z ∈ feasible B m) {d : Multipliers G} (hd : dualFeasible C ν d) :
    dualObjective B m d + penalty (z.1.1 - dualWeight B d) ≤ primalObjective C ν z := by
  have h (g : Fin G) : (d.1 g - d.2 g) * residual B m z.1 g ≤
      (d.1 g + d.2 g) * z.1.2.2 + C / G * (z.2.1 g + z.2.2 g) := by
    obtain ⟨hu, hv, hp, hn⟩ := hz.2 g
    obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hd.1 g
    linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hn hb,
      mul_le_mul_of_nonneg_right ha' hu, mul_le_mul_of_nonneg_right hb' hv]
  have hsum := sum_le_sum (s := Finset.univ) fun g _ ↦ h g
  rw [weighted_residual, hd.2.1, zero_mul, sub_zero, sum_add_distrib, ← sum_mul, ← mul_sum] at hsum
  rw [penalty_diff, dualObjective, primalObjective]
  linarith [mul_le_mul_of_nonneg_right hd.2.2 hz.1]

/-- For a primal-feasible `z` and dual-feasible `d` for the same problem, the dual
objective at `d` is at most the primal objective at `z`. -/
theorem weak_duality {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    {z : PrimalPoint G K} (hz : z ∈ feasible B m) {d : Multipliers G} (hd : dualFeasible C ν d) :
    dualObjective B m d ≤ primalObjective C ν z :=
  (le_add_of_nonneg_right (penalty_nonneg _)).trans (duality_gap_ge_penalty hz hd)

/-- If `z` is primal feasible, `d = (u,v)` is dual feasible, and their objectives
are equal, the slopes of `z` equal `(u − v)ᵀ B`. -/
theorem slopes_eq_dualWeight_of_eq {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    {z : PrimalPoint G K} (hz : z ∈ feasible B m) {d : Multipliers G} (hd : dualFeasible C ν d)
    (heq : primalObjective C ν z = dualObjective B m d) : z.1.1 = dualWeight B d := by
  by_contra hn
  linarith [duality_gap_ge_penalty hz hd, penalty_sub_pos hn]

-- The saddle integrand uses box-constrained multipliers before imposing balance and budget.
private def saddle (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C ν : ℝ) (x : Fit K)
    (d : Multipliers G) : ℝ := penalty x.1 + C * ν * x.2.2 +
      ∑ g, (d.1 g * (residual B m x g - x.2.2) + d.2 g * (-residual B m x g - x.2.2))

private def box (G : ℕ) (q : ℝ) : Set (Multipliers G) :=
  Icc 0 ((fun _ ↦ q), fun _ ↦ q)

private theorem saddle_expansion (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C ν : ℝ)
    (x : Fit K) (d : Multipliers G) : saddle B m C ν x d = dualObjective B m d +
      penalty (x.1 - dualWeight B d) - (∑ g, (d.1 g - d.2 g)) * x.2.1 +
      (C * ν - ∑ g, (d.1 g + d.2 g)) * x.2.2 := by
  have h (g : Fin G) : d.1 g * (residual B m x g - x.2.2) +
      d.2 g * (-residual B m x g - x.2.2) =
      (d.1 g - d.2 g) * residual B m x g - (d.1 g + d.2 g) * x.2.2 := by ring
  simp only [saddle, h, sum_sub_distrib, ← sum_mul]
  rw [weighted_residual, penalty_diff, dualObjective, sum_sub_distrib]
  ring

private theorem saddle_le {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ} {x : Fit K}
    (hx : 0 ≤ x.2.2) {d : Multipliers G} (hd : d ∈ box G (C / G)) :
    saddle B m C ν x d ≤ reducedObjective B m C ν x := by
  have h {a t q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ q) : a * t ≤ q * max t 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) ha).trans
      (mul_le_mul_of_nonneg_right ha' (le_max_right ..))
  unfold saddle reducedObjective
  rw [mul_sum]
  apply add_le_add_right
  apply sum_le_sum
  intro g _
  rw [tubeLoss_eq_slacks _ hx, mul_add]
  exact add_le_add (h (hd.1.1 g) (hd.2.1 g)) (h (hd.1.2 g) (hd.2.2 g))

private theorem exists_saddle_eq (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (ν : ℝ) {x : Fit K} (hx : 0 ≤ x.2.2) : ∃ d ∈ box G (C / G),
      saddle B m C ν x d = reducedObjective B m C ν x := by
  let q := C / G
  let pick (t : ℝ) : ℝ := if 0 < t then q else 0
  have hq : 0 ≤ q := div_nonneg hC (Nat.cast_nonneg G)
  have hp (t : ℝ) : pick t ∈ Icc 0 q := by dsimp [pick]; split <;> simp [*]
  have h (t : ℝ) : pick t * t = q * max t 0 := by
    by_cases ht : 0 < t
    · simp [pick, ht, max_eq_left ht.le]
    · simp [pick, ht, max_eq_right (le_of_not_gt ht)]
  let u (g : Fin G) := residual B m x g - x.2.2
  let v (g : Fin G) := -residual B m x g - x.2.2
  refine ⟨(pick ∘ u, pick ∘ v), ⟨⟨fun g ↦ (hp _).1, fun g ↦ (hp _).1⟩,
    ⟨fun g ↦ (hp _).2, fun g ↦ (hp _).2⟩⟩, ?_⟩
  unfold saddle reducedObjective
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [tubeLoss_eq_slacks _ hx, mul_add]
  exact congrArg₂ (· + ·) (h (u g)) (h (v g))

private theorem saddle_combine_fit (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C ν : ℝ)
    (d : Multipliers G) (x y : Fit K) {a b : ℝ} (hab : a + b = 1) :
    saddle B m C ν (a • x + b • y) d = a * saddle B m C ν x d + b * saddle B m C ν y d -
      a * b * penalty (x.1 - y.1) := by
  let h (x : Fit K) (g : Fin G) := d.1 g * (residual B m x g - x.2.2) +
    d.2 g * (-residual B m x g - x.2.2)
  have hh (g : Fin G) : h (a • x + b • y) g = a * h x g + b * h y g := by
    simp only [h, residual_mix _ _ _ _ hab, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  change penalty _ + C * ν * _ + (∑ g, h (a • x + b • y) g) = _
  simp only [hh, sum_mix, saddle, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, penalty_mix _ _ hab, h]
  ring

private theorem saddle_combine_dual (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) (C ν : ℝ)
    (x : Fit K) (d e : Multipliers G) {a b : ℝ} (hab : a + b = 1) :
    saddle B m C ν x (a • d + b • e) = a * saddle B m C ν x d + b * saddle B m C ν x e := by
  let h (d : Multipliers G) (g : Fin G) := d.1 g * (residual B m x g - x.2.2) +
    d.2 g * (-residual B m x g - x.2.2)
  have hh (g : Fin G) : h (a • d + b • e) g = a * h d g + b * h e g := by
    simp only [h, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  change _ + (∑ g, h (a • d + b • e) g) = _
  simp only [hh, sum_mix, saddle, h]
  linear_combination -(penalty x.1 + C * ν * x.2.2) * hab

-- Minimax on a compact neighborhood of an optimum supplies one supporting multiplier
-- for the entire neighborhood, rather than choosing a different multiplier for each fit.
private theorem local_certificate (B : Matrix (Fin G) (Fin K) ℝ) (m : Fin G → ℝ) {C ν : ℝ}
    (hC : 0 ≤ C) {x : Fit K}
    (hm : IsMinOn (reducedObjective B m C ν) {y | 0 ≤ y.2.2} x) {lo hi : Fit K}
    (hxbox : x ∈ Icc lo hi) (hlo : 0 ≤ lo.2.2) : ∃ d ∈ box G (C / G),
      ∀ y ∈ Icc lo hi, reducedObjective B m C ν x ≤ saddle B m C ν y d := by
  let X := Icc lo hi
  let Y := box G (C / G)
  let L := saddle B m C ν
  have cPi {n : ℕ} (u v : Fin n → ℝ) : Convex ℝ (Icc u v) :=
    pi_univ_Icc u v ▸ convex_pi fun _ _ ↦ convex_Icc _ _
  have cX : Convex ℝ X := by
    dsimp [X]
    rw [Icc_prod_eq, Icc_prod_eq lo.2 hi.2]
    exact (cPi _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have cY : Convex ℝ Y := by
    dsimp [Y, box]
    rw [Icc_prod_eq]
    exact (cPi _ _).prod (cPi _ _)
  have hq : 0 ≤ C / G := div_nonneg hC (Nat.cast_nonneg G)
  have hY : (0 : Multipliers G) ∈ Y := ⟨le_rfl, fun _ ↦ hq, fun _ ↦ hq⟩
  have cl (d : Multipliers G) : Continuous (L · d) := by
    unfold L saddle penalty residual Matrix.mulVec dotProduct
    fun_prop
  have cr (y : Fit K) : Continuous (L y) := by unfold L saddle; fun_prop
  have cv (d : Multipliers G) : ConvexOn ℝ X (L · d) := by
    refine ⟨cX, fun u _ v _ a b ha hb hab ↦ ?_⟩
    exact (saddle_combine_fit B m C ν d u v hab).le.trans
      (sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (penalty_nonneg _)))
  have cc (y : Fit K) : ConcaveOn ℝ Y (L y) :=
    ⟨cY, fun d _ e _ _ _ _ _ hab ↦ (saddle_combine_dual B m C ν y d e hab).ge⟩
  obtain ⟨a, ha, d, hd, hs⟩ := Sion.exists_isSaddlePointOn (f := L) ⟨x, hxbox⟩ cX isCompact_Icc
    (fun d _ ↦ (cl d).continuousOn.lowerSemicontinuousOn) (fun d _ ↦ (cv d).quasiconvexOn)
    cY ⟨0, hY⟩ isCompact_Icc (fun y _ ↦ (cr y).continuousOn.upperSemicontinuousOn)
    (fun y _ ↦ (cc y).quasiconcaveOn)
  have haε : 0 ≤ a.2.2 := hlo.trans ha.1.2.2
  obtain ⟨e, he, heq⟩ := exists_saddle_eq B m hC ν haε
  exact ⟨d, hd, fun y hy ↦ (isMinOn_iff.mp hm a haε).trans (heq.ge.trans (hs y hy e he))⟩

private theorem abs_dualWeight_le (B : Matrix (Fin G) (Fin K) ℝ) {q : ℝ} {d : Multipliers G}
    (hd : d ∈ box G q) (k : Fin K) : |dualWeight B d k| ≤ ∑ g, q * |B g k| := by
  change |∑ g, (d.1 g - d.2 g) * B g k| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have ha : d.1 g ∈ Icc 0 q := ⟨hd.1.1 g, hd.2.1 g⟩
  have hb : d.2 g ∈ Icc 0 q := ⟨hd.1.2 g, hd.2.2 g⟩
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- If `C ≥ 0` and `x` has nonnegative width and minimizes the reduced objective
over `ε ≥ 0`, a feasible dual pair `(u,v)` attains that value (zero duality gap), and the
slopes of `x` equal `(u − v)ᵀ B`. -/
theorem exists_dual_certificate {B : Matrix (Fin G) (Fin K) ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    (hC : 0 ≤ C) {x : Fit K} (hx : 0 ≤ x.2.2)
    (hm : IsMinOn (reducedObjective B m C ν) {y | 0 ≤ y.2.2} x) :
    ∃ d : Multipliers G, dualFeasible C ν d ∧ dualObjective B m d = reducedObjective B m C ν x ∧
      x.1 = dualWeight B d := by
  let W (k : Fin K) := |x.1 k| + ∑ g, C / G * |B g k|
  let lo : Fit K := (fun k ↦ -W k, x.2.1 - 1, 0)
  let hi : Fit K := (W, x.2.1 + 1, x.2.2 + 1)
  have hq := div_nonneg hC (Nat.cast_nonneg G)
  have hw (k : Fin K) : |x.1 k| ≤ W k := le_add_of_nonneg_right
    (sum_nonneg fun g _ ↦ mul_nonneg hq (abs_nonneg (B g k)))
  have memBox {w : Fin K → ℝ} {b e : ℝ} (hw' : ∀ k, |w k| ≤ W k)
      (hb₁ : x.2.1 - 1 ≤ b) (hb₂ : b ≤ x.2.1 + 1) (he₁ : 0 ≤ e) (he₂ : e ≤ x.2.2 + 1) :
      (w, b, e) ∈ Icc lo hi :=
    ⟨⟨fun k ↦ (abs_le.mp (hw' k)).1, hb₁, he₁⟩, ⟨fun k ↦ (abs_le.mp (hw' k)).2, hb₂, he₂⟩⟩
  have hxbox : x ∈ Icc lo hi := memBox hw (by linarith) (by linarith) hx (by linarith)
  obtain ⟨d, hd, hsupport⟩ := local_certificate B m hC hm hxbox (le_rfl : (0 : ℝ) ≤ 0)
  have hminor (w : Fin K → ℝ) (b e : ℝ) (hy : (w, b, e) ∈ Icc lo hi) :=
    (saddle_le (B := B) (m := m) (ν := ν) hx hd).trans (hsupport _ hy)
  simp only [saddle_expansion] at hminor
  have left := hminor _ _ _ (memBox hw (le_refl _) (by linarith) hx (by linarith))
  have right := hminor _ _ _ (memBox hw (by linarith) (le_refl _) hx (by linarith))
  have balance : (∑ g, (d.1 g - d.2 g)) = 0 := by linarith
  have wider := hminor _ x.2.1 _ (memBox hw (by linarith) (by linarith) (by linarith :
    0 ≤ x.2.2 + 1) (le_refl _))
  have budget : (∑ g, (d.1 g + d.2 g)) ≤ C * ν := by linarith
  have hd' : dualFeasible C ν d :=
    ⟨fun g ↦ ⟨⟨hd.1.1 g, hd.2.1 g⟩, hd.1.2 g, hd.2.2 g⟩, balance, budget⟩
  have hv (k : Fin K) : |dualWeight B d k| ≤ W k :=
    (abs_dualWeight_le B hd k).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hprobe := hsupport _ (memBox hv (by linarith : x.2.1 - 1 ≤ x.2.1) (by linarith)
    le_rfl (by linarith))
  simp only [saddle_expansion, balance, sub_self, penalty, Pi.zero_apply, zero_pow (by decide :
    2 ≠ 0), sum_const_zero, zero_div, add_zero, zero_mul, sub_zero, mul_zero] at hprobe
  have hz := withSlacks_mem B m hx
  have heq := (primalObjective_withSlacks B m C ν hx).trans
    (le_antisymm hprobe ((weak_duality hz hd').trans_eq (primalObjective_withSlacks B m C ν hx)))
  exact ⟨d, hd', heq.symm.trans (primalObjective_withSlacks B m C ν hx),
    slopes_eq_dualWeight_of_eq hz hd' heq⟩

/-! ## Optional scaling and selection of relative slope weights

These operations are separate from the ν-SVR objective: fitting does not implicitly center a
predictor, scale it, or constrain the sign of a slope. -/

/-- For `n` real observations, `Z_i = (x_i − μ)/s` with `μ = (∑ j, x_j)/n` and
`s = √((∑ j, (x_j − μ)²)/(n−1))`. The divisor is the sample divisor, not `n`.
If the sample deviation is zero (including a singleton), every score is zero in Lean. -/
def sampleZScore {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) : ℝ :=
  (x i - MathlibExt.Probability.Causality.popMean x) / √(MathlibExt.Probability.Causality.popVar x)

/-- The entry `(g,k)` is `(B_gk − μ)/s`, using a single mean `μ` and sample deviation `s`
over the product of row and column indices (divisor `G·K−1`). If `s = 0`, every entry is zero. -/
def sampleZScoreMatrix (B : Matrix (Fin G) (Fin K) ℝ) : Matrix (Fin G) (Fin K) ℝ :=
  Matrix.of fun g k ↦ sampleZScore (Function.uncurry B) (g, k)

/-- For any finite family `x` and real `c`, adding `c` to every entry leaves every
sample z-score unchanged, including at zero variance. -/
theorem sampleZScore_add_const {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℝ) :
    sampleZScore (fun i ↦ x i + c) = sampleZScore x := by
  funext i
  let : Nonempty ι := ⟨i⟩
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : MathlibExt.Probability.Causality.popMean (fun j ↦ x j + c) =
      MathlibExt.Probability.Causality.popMean x + c := by
    simp only [MathlibExt.Probability.Causality.popMean, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    field_simp
  simp only [sampleZScore, hm, MathlibExt.Probability.Causality.popVar_add_const,
    add_sub_add_right_eq_sub]

/-- For a finite family with every entry equal to `c`, every sample z-score is zero,
including for a singleton (where the sample-variance denominator vanishes). -/
theorem sampleZScore_const {ι : Type*} [Fintype ι] (c : ℝ) :
    sampleZScore (fun _ : ι ↦ c) = 0 := by
  funext i
  have hv := (MathlibExt.Probability.Causality.popVar_eq_zero_iff (fun _ : ι ↦ c)).2
    ⟨c, fun _ ↦ rfl⟩
  simp [sampleZScore, hv]

/-- For a slope vector `w`, set `s = ∑ k, max(w_k, 0)`. Return the relative weights
`some (k ↦ max(w_k, 0)/s)` if `s > 0`, and `none` otherwise; the intercept is not used. -/
def fractions (w : Fin K → ℝ) : Option (Fin K → ℝ) :=
  let s := ∑ k, max (w k) 0
  if 0 < s then some (fun k ↦ max (w k) 0 / s) else none

/-- For any slope vector `w`, `fractions w = none` if and only if `w_k ≤ 0` for every `k`. -/
theorem fractions_eq_none_iff (w : Fin K → ℝ) : fractions w = none ↔ ∀ k, w k ≤ 0 := by
  have hs := sum_pos_iff_of_nonneg (s := Finset.univ) (fun k _ ↦ le_max_right (w k) 0)
  simp [fractions, hs]

/-- If `fractions w = some p`, then `p_k ≥ 0` for every `k` and `∑ k, p_k = 1`. -/
theorem fractions_nonneg_sum_one {w p : Fin K → ℝ} (hp : fractions w = some p) :
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 := by
  simp only [fractions] at hp
  split at hp
  · rename_i hs
    cases hp
    refine ⟨fun k ↦ div_nonneg (le_max_right ..) hs.le, ?_⟩
    simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hs.ne']
  · contradiction

/-- For any slope vector `w` and scale `c > 0`, `fractions (c • w) = fractions w`,
including when the result is `none`. -/
theorem fractions_pos_smul (w : Fin K → ℝ) {c : ℝ} (hc : 0 < c) :
    fractions (c • w) = fractions w := by
  have h (k : Fin K) : max ((c • w) k) 0 = c * max (w k) 0 := by
    simp [mul_max_of_nonneg _ _ hc.le, smul_eq_mul]
  simp only [fractions, h, ← mul_sum, mul_pos_iff_of_pos_left hc, mul_div_mul_left _ _ hc.ne']

/-- Given an ordered parameter grid, slopes `w` and a real score `E`, form the list of
successful `fractions (w ν)` in grid order. Return its first minimizer of `E`, or `none`
if this list is empty. No requirement is made on `w` outside the grid. -/
def selectFractions (score : (Fin K → ℝ) → ℝ) (grid : List ℝ) (w : ℝ → Fin K → ℝ) :
    Option (Fin K → ℝ) :=
  (grid.filterMap fun ν ↦ fractions (w ν)).argmin score

/-- For any ordered grid, scores and slopes, selection returns `none` if and only if
`w ν k ≤ 0` for every parameter `ν` on the grid and every slope index `k`. -/
theorem selectFractions_eq_none_iff (score : (Fin K → ℝ) → ℝ) (grid : List ℝ)
    (w : ℝ → Fin K → ℝ) : selectFractions score grid w = none ↔ ∀ ν ∈ grid, ∀ k, w ν k ≤ 0 := by
  simp only [selectFractions, List.argmin_eq_none, List.filterMap_eq_nil_iff, fractions_eq_none_iff]

/-- If selection returns `some p`, then `p` is on the list `l` of successful fractions,
its score is no greater than that of any `q ∈ l`, and its first index in `l` is no greater
than that of any `q ∈ l` with score at most its own. Conversely these conditions select `p`. -/
theorem selectFractions_eq_some_iff (score : (Fin K → ℝ) → ℝ) (grid : List ℝ)
    (w : ℝ → Fin K → ℝ) (p : Fin K → ℝ) :
    let l := grid.filterMap fun ν ↦ fractions (w ν)
    selectFractions score grid w = some p ↔ p ∈ l ∧ (∀ q ∈ l, score p ≤ score q) ∧
      ∀ q ∈ l, score q ≤ score p → l.idxOf p ≤ l.idxOf q := by
  classical
  exact List.argmin_eq_some_iff

end

end Cslib.MachineLearning.NuSVR
