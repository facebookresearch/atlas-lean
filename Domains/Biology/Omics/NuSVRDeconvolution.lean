/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Sion

/-!
# Linear ν-support vector regression for cell-type deconvolution

The inputs are a standardized bulk expression profile `m` and a standardized signature matrix
`B`, indexed by gene first (the transpose of the cell-by-gene matrix in the mixture equation).
The fit uses unrestricted slopes and an unpenalized intercept. Only the slopes enter the
reported relative cell fractions. The
optimization results concern a single choice of `ν`. The final selection compares successful
fits for the three candidate values using squared reconstruction error, which has the same
ordering as RMSE for a fixed positive gene count. Signature construction and input
standardization are not part of the optimization problem.

Newman, Liu, Green, Gentles, Feng, Xu, Hoang, Diehn and Alizadeh, “Robust enumeration of cell
subsets from tissue expression profiles”, Nature Methods 12 (2015), 453–457, Online Methods,
“Deconvolution model” and “Support vector regression (SVR)”, doi:10.1038/nmeth.3337.
The optimization convention is that of Schölkopf, Smola, Williamson and Bartlett,
“New support vector algorithms”, Neural Computation 12 (2000), 1207–1245.
-/

@[expose] public section

namespace Domains.Biology.Omics.NuSVRDeconvolution

open Finset Set

noncomputable section

/-- The fitted slopes, unrestricted intercept, and tube half-width, respectively. -/
abbrev Fit (K : ℕ) := (Fin K → ℝ) × ℝ × ℝ

/-- The fit and the separate upper and lower slack vectors. -/
abbrev PrimalPoint (G K : ℕ) := Fit K × (Fin G → ℝ) × (Fin G → ℝ)

variable {G K : ℕ}

/-- Observed minus fitted expression for one gene, including the intercept. -/
def residual (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (x : Fit K) (g : Fin G) : ℝ :=
  m g - (∑ k, B g k * x.1 k) - x.2.1

/-- Linear ε-insensitive loss of a signed residual. -/
def tubeLoss (r ε : ℝ) : ℝ := max (|r| - ε) 0

/-- Half the Euclidean squared norm of the slopes; the intercept is not penalized. -/
def penalty (w : Fin K → ℝ) : ℝ := (∑ k, w k ^ 2) / 2

/-- Slack-form primal objective, with `C / G` charged per unit of slack. -/
def primalObjective (C ν : ℝ) (z : PrimalPoint G K) : ℝ :=
  penalty z.1.1 + C * ν * z.1.2.2 + C / G * ∑ g, (z.2.1 g + z.2.2 g)

/-- Both signed residual inequalities are needed; the two slacks need not be equal. -/
def feasible (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) : Set (PrimalPoint G K) :=
  {z | 0 ≤ z.1.2.2 ∧ ∀ g, 0 ≤ z.2.1 g ∧ 0 ≤ z.2.2 g ∧
    residual B m z.1 g ≤ z.1.2.2 + z.2.1 g ∧ -residual B m z.1 g ≤ z.1.2.2 + z.2.2 g}

/-- Objective after eliminating both slacks. Its domain is the half-space `0 ≤ x.2.2`. -/
def reducedObjective (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ) (x : Fit K) : ℝ :=
  penalty x.1 + C * ν * x.2.2 + C / G * ∑ g, tubeLoss (residual B m x g) x.2.2

/-- Lift a fit by taking the smallest feasible slack on each side of the tube. -/
def withSlacks (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (x : Fit K) : PrimalPoint G K :=
  (x, fun g ↦ max (residual B m x g - x.2.2) 0, fun g ↦ max (-residual B m x g - x.2.2) 0)

/-- For nonnegative width the two one-sided violations sum to the absolute residual loss. -/
theorem tubeLoss_eq_slacks (r : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    tubeLoss r ε = max (r - ε) 0 + max (-r - ε) 0 := by
  rcases le_total 0 r with hr | hr
  · simp [tubeLoss, abs_of_nonneg hr, max_eq_right (show -r - ε ≤ 0 by linarith)]
  · simp [tubeLoss, abs_of_nonpos hr, max_eq_right (show r - ε ≤ 0 by linarith)]

/-- The lifted fit is feasible for every nonnegative half-width. -/
theorem withSlacks_mem (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) {x : Fit K} (hx : 0 ≤ x.2.2) :
    withSlacks B m x ∈ feasible B m := by
  refine ⟨hx, fun g ↦ ⟨le_max_right .., le_max_right .., ?_, ?_⟩⟩ <;>
    apply sub_le_iff_le_add'.mp <;> exact le_max_left ..

/-- Eliminating slacks attains, rather than merely approaches, the reduced objective. -/
theorem primalObjective_withSlacks (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ)
    {x : Fit K} (hx : 0 ≤ x.2.2) : primalObjective C ν (withSlacks B m x) =
      reducedObjective B m C ν x := by
  simp [primalObjective, reducedObjective, withSlacks, tubeLoss_eq_slacks _ hx]

/-- No choice of feasible slacks improves on the reduced objective. -/
theorem reducedObjective_le_primalObjective {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ}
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

private theorem residual_mix (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (x y : Fit K)
    {a b : ℝ} (hab : a + b = 1) (g : Fin G) : residual B m (a • x + b • y) g =
      a * residual B m x g + b * residual B m y g := by
  simp only [residual, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h (k : Fin K) : B g k * (a * x.1 k + b * y.1 k) =
      a * (B g k * x.1 k) + b * (B g k * y.1 k) := by ring
  simp_rw [h]
  rw [sum_mix]
  linear_combination -(m g) * hab

/-- Feasibility is preserved by convex combinations of the entire fit and both slack vectors. -/
theorem convex_feasible (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) : Convex ℝ (feasible B m) := by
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

/-- The slack-form objective is jointly convex (its nonslope terms are affine). -/
theorem convexOn_primalObjective (C ν : ℝ) :
    ConvexOn ℝ univ (primalObjective (G := G) (K := K) C ν) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [primal_mix _ _ _ _ hab]
  exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (penalty_nonneg _))

/-- Strict Jensen inequality whenever the slopes differ, even if intercepts and slacks vary. -/
theorem primalObjective_mix_lt (C ν : ℝ) {x y : PrimalPoint G K} (hw : x.1.1 ≠ y.1.1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    primalObjective C ν (a • x + b • y) <
      a * primalObjective C ν x + b * primalObjective C ν y := by
  rw [primal_mix _ _ _ _ hab]
  exact sub_lt_self _ (mul_pos (mul_pos ha hb) (penalty_sub_pos hw))

/-- Slack elimination preserves minimizers in both directions. -/
theorem isMinOn_withSlacks_iff {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ}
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

/-- All optimal fits have the same slopes. Neither full rank nor uniqueness of the intercept
or half-width is required. -/
theorem optimal_slopes_unique {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ} (hC : 0 ≤ C)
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

private theorem continuous_reducedObjective (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ) :
    Continuous (reducedObjective B m C ν) := by
  unfold reducedObjective penalty tubeLoss residual
  fun_prop

private theorem sublevel_bounds (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) {C ν M : ℝ}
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

private theorem intercept_bound (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (x : Fit K) (g : Fin G)
    {W R : ℝ} (hw : ∀ k, |x.1 k| ≤ W) (hr : |residual B m x g| ≤ R) :
    |x.2.1| ≤ |m g| + (∑ k, |B g k| * W) + R := by
  have hd : |∑ k, B g k * x.1 k| ≤ ∑ k, |B g k| * W :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _))
  have hb : x.2.1 = (m g - ∑ k, B g k * x.1 k) - residual B m x g := by unfold residual; ring
  calc
    |x.2.1| = _ := congrArg abs hb
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add ((abs_sub _ _).trans (add_le_add_right hd _)) hr

/-- A global optimum exists for arbitrary expression data and any nonempty gene index.
Positive `C` and `ν` suffice; no rank, general-position, or strict-feasibility hypothesis is needed.
In particular this applies throughout the usual range `0 < ν ≤ 1`. -/
theorem exists_optimal_fit (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (hG : 0 < G)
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

/-- The two families of dual multipliers: positive and negative residuals, respectively. -/
abbrev Multipliers (G : ℕ) := (Fin G → ℝ) × (Fin G → ℝ)

/-- Feasible ν-SVR dual multipliers. The balance constraint comes from the free intercept. -/
def dualFeasible (C ν : ℝ) (d : Multipliers G) : Prop :=
  (∀ g, d.1 g ∈ Icc 0 (C / G) ∧ d.2 g ∈ Icc 0 (C / G)) ∧
    (∑ g, (d.1 g - d.2 g)) = 0 ∧ (∑ g, (d.1 g + d.2 g)) ≤ C * ν

/-- The signed linear combination of gene signature rows specified by the dual. -/
def dualWeight (B : Fin G → Fin K → ℝ) (d : Multipliers G) (k : Fin K) : ℝ :=
  ∑ g, (d.1 g - d.2 g) * B g k

/-- The concave quadratic dual objective, to be maximized over `dualFeasible`. -/
def dualObjective (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (d : Multipliers G) : ℝ :=
  (∑ g, (d.1 g - d.2 g) * m g) - penalty (dualWeight B d)

private theorem weighted_prediction (B : Fin G → Fin K → ℝ) (d : Multipliers G)
    (w : Fin K → ℝ) : (∑ g, (d.1 g - d.2 g) * ∑ k, B g k * w k) =
      ∑ k, dualWeight B d k * w k := by
  simp only [dualWeight, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

private theorem weighted_residual (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (d : Multipliers G)
    (x : Fit K) : (∑ g, (d.1 g - d.2 g) * residual B m x g) =
      (∑ g, (d.1 g - d.2 g) * m g) - (∑ k, dualWeight B d k * x.1 k) -
      (∑ g, (d.1 g - d.2 g)) * x.2.1 := by
  simp only [residual, mul_sub, sum_sub_distrib, ← sum_mul, weighted_prediction]

private theorem penalty_diff (w v : Fin K → ℝ) :
    penalty (w - v) = penalty w + penalty v - ∑ k, v k * w k := by
  unfold penalty
  simp only [Pi.sub_apply]
  have h (k : Fin K) : (w k - v k) ^ 2 = w k ^ 2 + v k ^ 2 - 2 * (v k * w k) := by ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  ring

/-- The primal-dual gap dominates half the squared distance from the represented slopes. -/
theorem duality_gap_ge_penalty {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ}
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

/-- Weak duality for every feasible primal-dual pair. -/
theorem weak_duality {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    {z : PrimalPoint G K} (hz : z ∈ feasible B m) {d : Multipliers G} (hd : dualFeasible C ν d) :
    dualObjective B m d ≤ primalObjective C ν z :=
  (le_add_of_nonneg_right (penalty_nonneg _)).trans (duality_gap_ge_penalty hz hd)

/-- At zero duality gap, the fitted slopes are exactly the signed sum of signature rows. -/
theorem slopes_eq_dualWeight_of_eq {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ}
    {z : PrimalPoint G K} (hz : z ∈ feasible B m) {d : Multipliers G} (hd : dualFeasible C ν d)
    (heq : primalObjective C ν z = dualObjective B m d) : z.1.1 = dualWeight B d := by
  by_contra hn
  linarith [duality_gap_ge_penalty hz hd, penalty_sub_pos hn]

-- The saddle integrand uses box-constrained multipliers before imposing balance and budget.
private def saddle (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ) (x : Fit K)
    (d : Multipliers G) : ℝ := penalty x.1 + C * ν * x.2.2 +
      ∑ g, (d.1 g * (residual B m x g - x.2.2) + d.2 g * (-residual B m x g - x.2.2))

private def box (G : ℕ) (q : ℝ) : Set (Multipliers G) :=
  Icc 0 ((fun _ ↦ q), fun _ ↦ q)

private theorem saddle_expansion (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ)
    (x : Fit K) (d : Multipliers G) : saddle B m C ν x d = dualObjective B m d +
      penalty (x.1 - dualWeight B d) - (∑ g, (d.1 g - d.2 g)) * x.2.1 +
      (C * ν - ∑ g, (d.1 g + d.2 g)) * x.2.2 := by
  have h (g : Fin G) : d.1 g * (residual B m x g - x.2.2) +
      d.2 g * (-residual B m x g - x.2.2) =
      (d.1 g - d.2 g) * residual B m x g - (d.1 g + d.2 g) * x.2.2 := by ring
  simp only [saddle, h, sum_sub_distrib, ← sum_mul]
  rw [weighted_residual, penalty_diff, dualObjective, sum_sub_distrib]
  ring

private theorem saddle_le {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ} {x : Fit K}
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

private theorem exists_saddle_eq (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) {C : ℝ}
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

private theorem saddle_combine_fit (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ)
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

private theorem saddle_combine_dual (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (C ν : ℝ)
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
private theorem local_certificate (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) {C ν : ℝ}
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
  have cl (d : Multipliers G) : Continuous (L · d) := by unfold L saddle penalty residual; fun_prop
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

private theorem abs_dualWeight_le (B : Fin G → Fin K → ℝ) {q : ℝ} {d : Multipliers G}
    (hd : d ∈ box G q) (k : Fin K) : |dualWeight B d k| ≤ ∑ g, q * |B g k| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro g _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have ha : d.1 g ∈ Icc 0 q := ⟨hd.1.1 g, hd.2.1 g⟩
  have hb : d.2 g ∈ Icc 0 q := ⟨hd.1.2 g, hd.2.2 g⟩
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

/-- Every reduced optimum admits feasible dual multipliers with the same objective value and
with slopes given by the signed combination of signature rows. In particular the representation
does not assume strong duality or a supplied optimality certificate. -/
theorem exists_dual_certificate {B : Fin G → Fin K → ℝ} {m : Fin G → ℝ} {C ν : ℝ} (hC : 0 ≤ C)
    {x : Fit K} (hx : 0 ≤ x.2.2) (hm : IsMinOn (reducedObjective B m C ν) {y | 0 ≤ y.2.2} x) :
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

/-- CIBERSORT's relative cell fractions: clip the slopes at zero and divide by their sum.
There is no estimate if no positive coefficient survives clipping. -/
def fractions (w : Fin K → ℝ) : Option (Fin K → ℝ) :=
  let s := ∑ k, max (w k) 0
  if 0 < s then some (fun k ↦ max (w k) 0 / s) else none

/-- A failed estimate is precisely an all-nonpositive fit. -/
theorem fractions_eq_none_iff (w : Fin K → ℝ) : fractions w = none ↔ ∀ k, w k ≤ 0 := by
  have hs := sum_pos_iff_of_nonneg (s := Finset.univ) (fun k _ ↦ le_max_right (w k) 0)
  simp [fractions, hs]

/-- Every returned estimate is a probability vector, including when some types are clipped. -/
theorem fractions_nonneg_sum_one {w p : Fin K → ℝ} (hp : fractions w = some p) :
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 := by
  simp only [fractions] at hp
  split at hp
  · rename_i hs
    cases hp
    refine ⟨fun k ↦ div_nonneg (le_max_right ..) hs.le, ?_⟩
    simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hs.ne']
  · contradiction

/-- Multiplying all slopes by the same positive factor preserves success, failure and fractions. -/
theorem fractions_pos_smul (w : Fin K → ℝ) {c : ℝ} (hc : 0 < c) :
    fractions (c • w) = fractions w := by
  have h (k : Fin K) : max ((c • w) k) 0 = c * max (w k) 0 := by
    simp [mul_max_of_nonneg _ _ hc.le, smul_eq_mul]
  simp only [fractions, h, ← mul_sum, mul_pos_iff_of_pos_left hc, mul_div_mul_left _ _ hc.ne']

/-- Reconstruction error for reported fractions: the squared discrepancies from the mixture
`p × B`, without the SVR intercept. For `G > 0` its ordering is the ordering of RMSE. -/
def reconstructionError (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (p : Fin K → ℝ) : ℝ :=
  ∑ g, (m g - ∑ k, B g k * p k) ^ 2

/-- Choose the available candidate with lower score, preferring the left on ties. -/
def better {α : Type*} (score : α → ℝ) : Option α → Option α → Option α
  | none, q => q
  | some p, none => some p
  | some p, some q => if score p ≤ score q then some p else some q

private theorem better_spec {α : Type*} (score : α → ℝ) (p q : Option α) :
    (better score p q = none ↔ p = none ∧ q = none) ∧
      ∀ r, better score p q = some r → (some r = p ∨ some r = q) ∧
        ∀ s, (some s = p ∨ some s = q) → score r ≤ score s := by
  cases p <;> cases q <;> simp [better]
  split <;> simp [*]
  linarith

/-- Select the relative fractions with smallest reconstruction error among the fitted slopes
at ν = 1/4, 1/2 and 3/4, in that order. Failed fits are ignored; earlier fits win ties. -/
def selectFractions (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (slopes : ℝ → Fin K → ℝ) :
    Option (Fin K → ℝ) :=
  let best := better (reconstructionError B m)
  best (fractions (slopes (1 / 4))) (best (fractions (slopes (1 / 2))) (fractions (slopes (3 / 4))))

/-- Selection fails exactly when all three fits have no positive slope. -/
theorem selectFractions_eq_none_iff (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ)
    (w : ℝ → Fin K → ℝ) : selectFractions B m w = none ↔ (∀ k, w (1 / 4) k ≤ 0) ∧
      (∀ k, w (1 / 2) k ≤ 0) ∧ (∀ k, w (3 / 4) k ≤ 0) := by
  simp only [selectFractions, (better_spec _ _ _).1, fractions_eq_none_iff]

/-- A selected estimate comes from one of the three fits and scores no worse than any
successful candidate. -/
theorem selectFractions_spec (B : Fin G → Fin K → ℝ) (m : Fin G → ℝ) (w : ℝ → Fin K → ℝ)
    {p : Fin K → ℝ} (hp : selectFractions B m w = some p) :
    (∃ ν ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ), fractions (w ν) = some p) ∧
      ∀ ν ∈ ({1 / 4, 1 / 2, 3 / 4} : Finset ℝ), ∀ q, fractions (w ν) = some q →
        reconstructionError B m p ≤ reconstructionError B m q := by
  classical
  let f := reconstructionError B m
  let u := fractions (w (1 / 4))
  let v := fractions (w (1 / 2))
  let t := fractions (w (3 / 4))
  change better f u (better f v t) = some p at hp
  have ⟨hsrc, hmin⟩ := (better_spec f u _).2 p hp
  have hvt := better_spec f v t
  constructor
  · rcases hsrc with hu | h
    · exact ⟨1 / 4, by simp, hu.symm⟩
    · rcases (hvt.2 p h.symm).1 with hv | ht
      · exact ⟨1 / 2, by simp, hv.symm⟩
      · exact ⟨3 / 4, by simp, ht.symm⟩
  · intro ν hν q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hν
    rcases hν with rfl | rfl | rfl
    · exact hmin q (Or.inl hq.symm)
    all_goals
      cases h : better f v t with
      | none => simp_all [u, v, t]
      | some r =>
        apply (hmin r (Or.inr h.symm)).trans
        apply (hvt.2 r h).2
        first | exact Or.inl hq.symm | exact Or.inr hq.symm

end

end Domains.Biology.Omics.NuSVRDeconvolution
