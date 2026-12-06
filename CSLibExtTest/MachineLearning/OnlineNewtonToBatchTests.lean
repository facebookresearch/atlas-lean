/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineNewtonToBatch
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators ENNReal InnerProductSpace
open scoped Matrix

/-!
# Online Newton step batch guarantees tests

Worked checks in one dimension: a scaled logarithmic loss on a closed ball
with Dirac example and parameter laws instantiating the three risk
corollaries at horizon four, explicit iterate and Gram values through
uniqueness with clamping and feasibility, a non-constant strict past
measurability check on the coordinate process, and axiom audits.
-/

namespace CSLibExt.MachineLearning.OnlineNewtonToBatchTests

open Cslib.MachineLearning.LinearBandit
open Cslib.MachineLearning.OnlineNewtonStep
open CSLibExt.MachineLearning.OnlineNewtonToBatch
open CSLibExt.MachineLearning.OnlineToBatch
open CSLibExt.MachineLearning.GeneralizationBounds
open MathlibExt.Analysis.Convex.GeneralizedProjection
open MeasureTheory ProbabilityTheory Real

/-- Point of the one-dimensional Euclidean space with coordinate `r`. -/
noncomputable def pt (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]

/-- Test decision set: the unit ball around `2`, i.e. coordinates in `[1, 3]`. -/
noncomputable def tK : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall (pt 2) 1

private theorem inner_eq_dot (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

private theorem norm_sq_fin1 (w : EuclideanSpace ℝ (Fin 1)) :
    ‖w‖ ^ 2 = ((WithLp.ofLp w) 0) ^ 2 := by
  have h1 : (⟪w, w⟫_ℝ) = ‖w‖ ^ 2 := by exact_mod_cast inner_self_eq_norm_sq_to_K w
  have h2 : (⟪w, w⟫_ℝ) = ((WithLp.ofLp w) 0) ^ 2 := by
    rw [inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_one]
    ring
  rw [← h1, h2]

private theorem coord_mem_ball (c : ℝ) (z : EuclideanSpace ℝ (Fin 1))
    (hz : z ∈ Metric.closedBall (pt c) 1) :
    c - 1 ≤ (WithLp.ofLp z) 0 ∧ (WithLp.ofLp z) 0 ≤ c + 1 := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hsq : ‖z - pt c‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [norm_sq_fin1] at hsq
  have hcoord : (WithLp.ofLp (z - pt c)) 0 = (WithLp.ofLp z) 0 - c := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, pt, Matrix.cons_val_zero]
  rw [hcoord] at hsq
  have habs : |(WithLp.ofLp z) 0 - c| ≤ 1 := by
    have h := abs_le_of_sq_le_sq hsq (by norm_num)
    simpa using h
  rw [abs_le] at habs
  constructor <;> linarith [habs.1, habs.2]

private theorem dist_pt (r s : ℝ) : dist (pt r) (pt s) = |r - s| := by
  have hsq : dist (pt r) (pt s) ^ 2 = (r - s) ^ 2 := by
    rw [dist_eq_norm, norm_sq_fin1]
    congr 1
  have hnn : 0 ≤ dist (pt r) (pt s) := dist_nonneg
  calc dist (pt r) (pt s) = Real.sqrt (dist (pt r) (pt s) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ = Real.sqrt ((r - s) ^ 2) := by rw [hsq]
    _ = |r - s| := Real.sqrt_sq_eq_abs _

private theorem hmem_pt (r : ℝ) (h1 : 1 ≤ r) (h3 : r ≤ 3) : pt r ∈ tK := by
  have h : pt r ∈ Metric.closedBall (pt 2) 1 := by
    rw [Metric.mem_closedBall, dist_pt]
    rw [abs_le]
    constructor <;> linarith
  exact h

private theorem coord_of_mem (z : EuclideanSpace ℝ (Fin 1)) (hz : z ∈ tK) :
    1 ≤ (WithLp.ofLp z) 0 ∧ (WithLp.ofLp z) 0 ≤ 3 := by
  have hzK : z ∈ Metric.closedBall (pt 2) 1 := hz
  have h := coord_mem_ball 2 z hzK
  constructor <;> linarith [h.1, h.2]

/-- Log of three, the exp-concavity parameter for the scaled log loss. -/
noncomputable def tLog3 : ℝ := Real.log 3

private theorem hLog3_pos : 0 < tLog3 := by
  rw [tLog3]
  exact Real.log_pos (by norm_num)

/-- Scaled log loss on `[1, 3]` with values in `[0, 1]`: `1 - log c / log 3`. -/
noncomputable def tLoss : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ :=
  fun w _ => 1 - Real.log ((WithLp.ofLp w) 0) / tLog3

/-- Subgradients of the scaled log loss: `-1 / (c * log 3)` in coordinates. -/
noncomputable def tSub : EuclideanSpace ℝ (Fin 1) → Fin 1 →
    EuclideanSpace ℝ (Fin 1) :=
  fun w _ => pt (-1 / ((WithLp.ofLp w) 0 * tLog3))

/-- Constant Dirac example sequence on the one-point space. -/
noncomputable def tZ : ℕ → Fin 1 → Fin 1 := fun _ _ => 0

private theorem hK_compact : IsCompact tK := isCompact_closedBall _ _

private theorem hK_diam : Metric.diam tK ≤ 2 := by
  have h2 : tK = Metric.closedBall (pt 2) 1 := rfl
  have h : Metric.diam (Metric.closedBall (pt 2) 1) ≤ 2 * 1 :=
    Metric.diam_closedBall (by norm_num)
  rw [h2]
  linarith [h]

private theorem hx0_mem : pt 2 ∈ tK := hmem_pt 2 (by norm_num) (by norm_num)

private theorem hu_mem : pt 1 ∈ tK := hmem_pt 1 le_rfl (by norm_num)

private theorem hZ_meas : ∀ t, Measurable (tZ t) := fun _ => measurable_const

private theorem hZ_indep : iIndepFun tZ (Measure.dirac (0 : Fin 1)) := by
  rw [iIndepFun_iff]
  intro s f hf
  have hbot : ∀ i ∈ s, f i = ∅ ∨ f i = Set.univ := by
    intro i hi
    have hfi := hf i hi
    have hconst : tZ i = fun _ : Fin 1 => (0 : Fin 1) := rfl
    rw [hconst, MeasurableSpace.comap_const] at hfi
    rw [MeasurableSpace.measurableSet_bot_iff] at hfi
    exact hfi
  by_cases h : ∃ i ∈ s, f i = ∅
  · obtain ⟨i, hi, hfi⟩ := h
    have h0 : (Measure.dirac (0 : Fin 1)) (f i) = 0 := by
      rw [hfi, measure_empty]
    have hsub : (⋂ j ∈ s, f j) ⊆ f i := by
      intro ω hω
      simp only [Set.mem_iInter] at hω
      exact hω i hi
    have hle : (Measure.dirac (0 : Fin 1)) (⋂ j ∈ s, f j) = 0 :=
      le_antisymm
        (calc (Measure.dirac (0 : Fin 1)) (⋂ j ∈ s, f j)
            ≤ (Measure.dirac (0 : Fin 1)) (f i) := measure_mono hsub
          _ = 0 := h0)
        zero_le
    rw [hle]
    exact (Finset.prod_eq_zero hi h0).symm
  · have hne : ∀ i ∈ s, f i ≠ ∅ := fun i hi h0 => h ⟨i, hi, h0⟩
    have huniv : ∀ i ∈ s, f i = Set.univ := by
      intro i hi
      rcases hbot i hi with h0 | hu
      · exact absurd h0 (hne i hi)
      · exact hu
    have hinter : (⋂ j ∈ s, f j) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      simp only [Set.mem_iInter]
      intro j hj
      rw [huniv j hj]
      exact Set.mem_univ ω
    rw [hinter, measure_univ]
    have h1 : ∀ i ∈ s, (Measure.dirac (0 : Fin 1)) (f i) = 1 := fun i hi => by
      rw [huniv i hi, measure_univ]
    calc (1 : ℝ≥0∞) = ∏ _ ∈ s, 1 := (Finset.prod_const_one).symm
      _ = ∏ i ∈ s, (Measure.dirac (0 : Fin 1)) (f i) :=
        Finset.prod_congr rfl (fun i hi => (h1 i hi).symm)

private theorem hZ_law : ∀ t,
    (Measure.dirac (0 : Fin 1)).map (tZ t) = Measure.dirac (0 : Fin 1) := by
  intro t
  simp [tZ]

private theorem hLoss_mem (w : EuclideanSpace ℝ (Fin 1)) (hw : w ∈ tK)
    (z : Fin 1) : tLoss w z ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hc1, hc3⟩ := coord_of_mem w hw
  have hcpos : 0 < (WithLp.ofLp w) 0 := by linarith
  have hlog_nn : 0 ≤ Real.log ((WithLp.ofLp w) 0) :=
    Real.log_nonneg hc1
  have hlog_le : Real.log ((WithLp.ofLp w) 0) ≤ tLog3 := by
    rw [tLog3]
    exact Real.log_le_log hcpos hc3
  rw [Set.mem_Icc]
  simp only [tLoss]
  have hLpos := hLog3_pos
  constructor
  · have hdiv : Real.log ((WithLp.ofLp w) 0) / tLog3 ≤ 1 := by
      rw [div_le_one hLpos]
      exact hlog_le
    linarith
  · have hdiv : 0 ≤ Real.log ((WithLp.ofLp w) 0) / tLog3 :=
      div_nonneg hlog_nn hLpos.le
    linarith

private theorem hLoss_bdd (w : EuclideanSpace ℝ (Fin 1)) (hw : w ∈ tK)
    (z : Fin 1) : |tLoss w z| ≤ 1 := by
  have h := hLoss_mem w hw z
  rw [Set.mem_Icc] at h
  rw [abs_of_nonneg (by linarith : 0 ≤ tLoss w z)]
  exact h.2

private theorem hexp_dirac :
    ∀ z : Fin 1, ConcaveOn ℝ tK
      fun w => Real.exp (-(tLog3 * tLoss w z)) := by
  intro z
  have hz0 : z = 0 := Subsingleton.elim z 0
  subst hz0
  have hKcvx : Convex ℝ tK := convex_closedBall (pt 2) 1
  have hexp_eq : ∀ w ∈ tK,
      Real.exp (-(tLog3 * tLoss w 0)) = (WithLp.ofLp w) 0 / 3 := by
    intro w hw
    have hc1 := (coord_of_mem w hw).1
    have hcpos : 0 < (WithLp.ofLp w) 0 := by linarith
    simp only [tLoss]
    have hLne : tLog3 ≠ 0 := ne_of_gt hLog3_pos
    have halg : -(tLog3 * (1 - Real.log ((WithLp.ofLp w) 0) / tLog3))
        = Real.log ((WithLp.ofLp w) 0) - tLog3 := by
      field_simp
      ring
    rw [halg, tLog3, Real.exp_sub, Real.exp_log hcpos,
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  refine ⟨hKcvx, ?_⟩
  intro x hx y hy a b ha hb hab
  have e1 : (fun w => Real.exp (-(tLog3 * tLoss w 0))) x
      = (WithLp.ofLp x) 0 / 3 :=
    hexp_eq x hx
  have e2 : (fun w => Real.exp (-(tLog3 * tLoss w 0))) y
      = (WithLp.ofLp y) 0 / 3 :=
    hexp_eq y hy
  have e3 : (fun w => Real.exp (-(tLog3 * tLoss w 0))) (a • x + b • y)
      = (WithLp.ofLp (a • x + b • y)) 0 / 3 :=
    hexp_eq _ (hKcvx hx hy ha hb hab)
  rw [e1, e2, e3]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have heq : a * ((WithLp.ofLp x) 0 / 3) + b * ((WithLp.ofLp y) 0 / 3)
      = (a * (WithLp.ofLp x) 0 + b * (WithLp.ofLp y) 0) / 3 := by ring
  exact le_of_eq heq

private theorem norm_pt (r : ℝ) : ‖pt r‖ = |r| := by
  have hsq : ‖pt r‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_fin1]
    rfl
  have hnn : 0 ≤ ‖pt r‖ := norm_nonneg _
  calc ‖pt r‖ = Real.sqrt (‖pt r‖ ^ 2) := (Real.sqrt_sq hnn).symm
    _ = Real.sqrt (r ^ 2) := by rw [hsq]
    _ = |r| := Real.sqrt_sq_eq_abs _

private theorem hLoss_meas : Measurable (Function.uncurry tLoss) := by
  show Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
    1 - Real.log ((WithLp.ofLp p.1) 0) / tLog3
  have hcoord : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      (WithLp.ofLp p.1) 0 :=
    (measurable_pi_apply 0).comp
      ((WithLp.measurable_ofLp 2 (Fin 1 → ℝ)).comp measurable_fst)
  exact measurable_const.sub (hcoord.log.div_const tLog3)

private theorem hSub_meas : Measurable (Function.uncurry tSub) := by
  show Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
    pt (-1 / ((WithLp.ofLp p.1) 0 * tLog3))
  have hcoord : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      (WithLp.ofLp p.1) 0 :=
    (measurable_pi_apply 0).comp
      ((WithLp.measurable_ofLp 2 (Fin 1 → ℝ)).comp measurable_fst)
  have hden : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      (WithLp.ofLp p.1) 0 * tLog3 :=
    hcoord.mul_const tLog3
  have hinv : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      ((WithLp.ofLp p.1) 0 * tLog3)⁻¹ :=
    hden.inv
  have hval : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      -1 / ((WithLp.ofLp p.1) 0 * tLog3) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
        -1 / ((WithLp.ofLp p.1) 0 * tLog3)) =
        (fun p => (-1 : ℝ) * ((WithLp.ofLp p.1) 0 * tLog3)⁻¹) := by
      funext p
      rw [div_eq_mul_inv]
    rw [heq]
    exact measurable_const.mul hinv
  have hvec : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      (![-1 / ((WithLp.ofLp p.1) 0 * tLog3)] : Fin 1 → ℝ) := by
    apply Measurable.of_eval
    intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have heq : (fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
        (![-1 / ((WithLp.ofLp p.1) 0 * tLog3)] : Fin 1 → ℝ) 0) =
        (fun p => -1 / ((WithLp.ofLp p.1) 0 * tLog3)) := by
      funext p
      rfl
    rw [heq]
    exact hval
  have hpt : (fun p : EuclideanSpace ℝ (Fin 1) × Fin 1 =>
      pt (-1 / ((WithLp.ofLp p.1) 0 * tLog3))) =
      (fun p => WithLp.toLp 2
        (![-1 / ((WithLp.ofLp p.1) 0 * tLog3)] : Fin 1 → ℝ)) := by
    rfl
  rw [hpt]
  exact (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp hvec

private theorem hSub_ineq : ∀ w ∈ tK, ∀ z : Fin 1, ∀ v ∈ tK,
    tLoss w z + ⟪tSub w z, v - w⟫_ℝ ≤ tLoss v z := by
  intro w hw z v hv
  have hz0 : z = 0 := Subsingleton.elim z 0
  subst hz0
  have hc1 := (coord_of_mem w hw).1
  have hd1 := (coord_of_mem v hv).1
  have hcpos : 0 < (WithLp.ofLp w) 0 := by linarith
  have hdpos : 0 < (WithLp.ofLp v) 0 := by linarith
  have hLpos := hLog3_pos
  have hcne : (WithLp.ofLp w) 0 ≠ 0 := ne_of_gt hcpos
  have hLne : tLog3 ≠ 0 := ne_of_gt hLpos
  have hinner : ⟪tSub w 0, v - w⟫_ℝ =
      (-1 / ((WithLp.ofLp w) 0 * tLog3)) *
        ((WithLp.ofLp v) 0 - (WithLp.ofLp w) 0) := by
    rw [inner_eq_dot]
    simp only [tSub, pt, WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply,
      dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
  simp only [tLoss, hinner]
  have hlog' : Real.log ((WithLp.ofLp v) 0) - Real.log ((WithLp.ofLp w) 0)
      ≤ (WithLp.ofLp v) 0 / (WithLp.ofLp w) 0 - 1 := by
    have h := Real.log_le_sub_one_of_pos
      (show (0 : ℝ) < (WithLp.ofLp v) 0 / (WithLp.ofLp w) 0 by positivity)
    rw [Real.log_div (ne_of_gt hdpos) hcne] at h
    exact h
  have hlog_poly : (WithLp.ofLp w) 0 *
      (Real.log ((WithLp.ofLp v) 0) - Real.log ((WithLp.ofLp w) 0))
      ≤ (WithLp.ofLp v) 0 - (WithLp.ofLp w) 0 := by
    have h := mul_le_mul_of_nonneg_left hlog' hcpos.le
    have hrhs : (WithLp.ofLp w) 0 *
        ((WithLp.ofLp v) 0 / (WithLp.ofLp w) 0 - 1)
        = (WithLp.ofLp v) 0 - (WithLp.ofLp w) 0 := by
      field_simp
    rw [hrhs] at h
    exact h
  rw [mul_sub] at hlog_poly
  field_simp
  nlinarith [hlog_poly, hcpos, hdpos, hLpos, mul_pos hcpos hLpos,
    mul_pos hdpos hLpos]

private theorem hSub_bdd : ∀ w ∈ tK, ∀ z : Fin 1, ‖tSub w z‖ ≤ 1 / tLog3 := by
  intro w hw z
  have hz0 : z = 0 := Subsingleton.elim z 0
  subst hz0
  obtain ⟨hc1, _⟩ := coord_of_mem w hw
  have hcpos : 0 < (WithLp.ofLp w) 0 := by linarith
  have hLpos := hLog3_pos
  have hden_pos : 0 < (WithLp.ofLp w) 0 * tLog3 := mul_pos hcpos hLpos
  have hneg : -1 / ((WithLp.ofLp w) 0 * tLog3) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hden_pos
  simp only [tSub, norm_pt]
  rw [abs_of_neg hneg, neg_div, neg_neg,
    one_div_le_one_div hden_pos hLpos]
  calc tLog3 = 1 * tLog3 := by ring
    _ ≤ (WithLp.ofLp w) 0 * tLog3 :=
      mul_le_mul_of_nonneg_right hc1 hLpos.le

private theorem hG_pos : 0 < (1 : ℝ) / tLog3 := one_div_pos.mpr hLog3_pos

/-- Expected risk instantiation at horizon four with Dirac laws. -/
example :=
  integral_risk_ons_average_le hK_compact hLoss_meas hLog3_pos hG_pos
    (show (0 : ℝ) < 2 by norm_num) hexp_dirac hK_diam hLoss_bdd hZ_meas
    hZ_indep hZ_law hSub_meas hSub_ineq hSub_bdd hx0_mem hu_mem le_rfl

/-- High-probability instantiation at horizon four with Dirac laws. -/
example :=
  measureReal_risk_ons_average_gt_le hK_compact hLoss_meas hLog3_pos hG_pos
    (show (0 : ℝ) < 2 by norm_num) hexp_dirac hK_diam hLoss_mem hZ_meas
    hZ_indep hZ_law hSub_meas hSub_ineq hSub_bdd hx0_mem hu_mem le_rfl
    (show (0 : ℝ) < 1 / 2 by norm_num)

/-- Zero-one high-probability instantiation at horizon four. -/
example :=
  measureReal_risk_ons_average_gt_le_zero_one hK_compact hLoss_meas hLog3_pos
    hG_pos (show (0 : ℝ) < 2 by norm_num) hexp_dirac hK_diam hLoss_mem
    hZ_meas hZ_indep hZ_law hSub_meas hSub_ineq hSub_bdd hx0_mem hu_mem
    le_rfl (show (0 : ℝ) < 1 / 2 by norm_num)

/-- Constant gradient sequence at `-1 / 3`, the slope of `-log` at `3`. -/
noncomputable def tgOns : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => pt (-1 / 3)

/-- Constant play sequence at the boundary point `3` (clamped). -/
noncomputable def txOns : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => pt 3

/-- Update map ignoring the point: constant `-1 / 3` gradients. -/
noncomputable def gOns : ℕ → EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) :=
  fun t _ => tgOns t

/-- Gram diagonal value after `n` rank-one updates of `(-1 / 3) ^ 2` on seed `1`. -/
noncomputable def ddOns (n : ℕ) : ℝ := 1 + (n : ℝ) / 9

/-- The Gram matrices of the clamped run: seed `1` plus `n` rank-one updates. -/
noncomputable def tgramOns (n : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ellipticalGram ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun s => WithLp.ofLp (tgOns s)) n

/-- The Newton point before projection at round `t`, with `γ = 1 / 4`. -/
noncomputable def tnewtonOns (t : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  txOns t - ((1 / 4 : ℝ))⁻¹ • WithLp.toLp 2
    ((tgramOns (t + 1))⁻¹ *ᵥ WithLp.ofLp (tgOns t))

private theorem hmem3Ons : pt 3 ∈ tK := hmem_pt 3 (by norm_num) le_rfl

private theorem hAmulOns (n : ℕ) (w : Fin 1 → ℝ) :
    tgramOns n *ᵥ w = ![ddOns n * w 0] := by
  have hop : ∀ c : ℝ, ∀ u : Fin 1 → ℝ, MulOpposite.op c • u = c • u := by
    intro c u
    simp
  have hgram : tgramOns n
      = (1 : ℝ) • 1 + ∑ s ∈ Finset.range n,
        Matrix.vecMulVec ![-1 / 3] ![-1 / 3] :=
    rfl
  rw [hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sum_mulVec]
  ext i
  rw [Subsingleton.elim i 0]
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.vecMulVec_mulVec, hop,
    dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, Pi.smul_apply,
    smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ddOns]
  ring

private theorem hseedOns :
    ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (show (0 : ℝ) < 1 by norm_num)

private theorem hdd_posOns (n : ℕ) : 0 < ddOns n := by
  simp only [ddOns]
  positivity

private theorem hNewton_dirOns (n : ℕ) :
    (tgramOns n)⁻¹ *ᵥ ![-1 / 3] = ![(-1 / 3) / ddOns n] := by
  have hdd_ne : ddOns n ≠ 0 := ne_of_gt (hdd_posOns n)
  have hAv : tgramOns n *ᵥ ![(-1 / 3) / ddOns n] = ![-1 / 3] := by
    rw [hAmulOns]
    ext i
    rw [Subsingleton.elim i 0]
    simp only [Matrix.cons_val_zero]
    field_simp
  have hdet : IsUnit (tgramOns n).det :=
    (ellipticalGram_posDef hseedOns _ n).det_pos.ne'.isUnit
  conv_lhs => rw [← hAv]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private theorem toQFOns (A : Matrix (Fin 1) (Fin 1) ℝ) (w : Fin 1 → ℝ) :
    Matrix.toQuadraticForm' A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

private theorem hqformOns (n : ℕ) (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toQuadraticForm' (tgramOns n) (WithLp.ofLp v) =
      ddOns n * ((WithLp.ofLp v) 0) ^ 2 := by
  simp only [toQFOns]
  rw [hAmulOns]
  simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
  ring

private theorem hgenOns (t : ℕ) :
    IsGenProj tK (tgramOns (t + 1)) (tnewtonOns t) (pt 3) := by
  have hof : WithLp.ofLp (tgOns t) = ![-1 / 3] := rfl
  have otx : WithLp.ofLp (txOns t) = ![3] := rfl
  have op3 : WithLp.ofLp (pt 3) = ![3] := rfl
  have hγinv : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
  have hN : WithLp.ofLp (tnewtonOns t)
      = ![3] - (4 : ℝ) • ![(-1 / 3) / ddOns (t + 1)] := by
    simp only [tnewtonOns, WithLp.ofLp_sub, WithLp.ofLp_smul, otx, hof,
      hNewton_dirOns, hγinv]
  have hLc : (WithLp.ofLp (pt 3 - tnewtonOns t)) 0
      = 4 * ((-1 / 3) / ddOns (t + 1)) := by
    rw [WithLp.ofLp_sub, op3, hN]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hRc : ∀ z : EuclideanSpace ℝ (Fin 1),
      (WithLp.ofLp (z - tnewtonOns t)) 0
        = (WithLp.ofLp z) 0 - 3 + 4 * ((-1 / 3) / ddOns (t + 1)) := by
    intro z
    rw [WithLp.ofLp_sub, hN]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hdd : 0 < ddOns (t + 1) := hdd_posOns _
  have hc_neg : 4 * ((-1 / 3) / ddOns (t + 1)) < 0 := by
    have hneg : (-1 / 3) / ddOns (t + 1) < 0 := by
      rw [div_eq_mul_inv]
      exact mul_neg_of_neg_of_pos (by norm_num) (inv_pos.mpr hdd)
    linarith
  refine ⟨hmem3Ons, ?_⟩
  intro z hz
  have hzK : z ∈ Metric.closedBall (pt 2) 1 := hz
  have hz0 : (WithLp.ofLp z) 0 ≤ 3 := by
    have h2 := (coord_mem_ball 2 z hzK).2
    linarith
  have hle : (WithLp.ofLp (z - tnewtonOns t)) 0
      ≤ (WithLp.ofLp (pt 3 - tnewtonOns t)) 0 := by
    rw [hLc, hRc]
    linarith [hz0]
  have hsq : ((WithLp.ofLp (pt 3 - tnewtonOns t)) 0) ^ 2
      ≤ ((WithLp.ofLp (z - tnewtonOns t)) 0) ^ 2 := by
    have h1 : 0 ≤ -((WithLp.ofLp (pt 3 - tnewtonOns t)) 0) := by
      rw [hLc]
      linarith [hc_neg]
    have h2 : -((WithLp.ofLp (pt 3 - tnewtonOns t)) 0)
        ≤ -((WithLp.ofLp (z - tnewtonOns t)) 0) := by
      linarith [hle]
    have h3 := pow_le_pow_left₀ h1 h2 2
    rwa [neg_sq, neg_sq] at h3
  rw [hqformOns, hqformOns]
  exact mul_le_mul_of_nonneg_left hsq hdd.le

private theorem hrunOns : IsONSRun tK (1 / 4) 1
    (fun t => gOns t (txOns t)) txOns := by
  have hmem : txOns 0 ∈ tK := by
    have : txOns 0 = pt 3 := rfl
    rw [this]
    exact hmem3Ons
  refine ⟨hmem, fun t => ?_⟩
  have hgram : ellipticalGram ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun s => WithLp.ofLp ((fun t => gOns t (txOns t)) s)) (t + 1)
      = tgramOns (t + 1) := by
    rfl
  have hgt : (fun t => gOns t (txOns t)) t = tgOns t := rfl
  rw [hgram, hgt]
  have hnewton : txOns t - ((1 / 4 : ℝ))⁻¹ • WithLp.toLp 2
      ((tgramOns (t + 1))⁻¹ *ᵥ WithLp.ofLp (tgOns t)) = tnewtonOns t := rfl
  rw [hnewton]
  exact hgenOns t

private theorem hKcvxOns : Convex ℝ tK := convex_closedBall (pt 2) 1

/-- Uniqueness identifies the clamped run with the recursion. -/
private theorem heqOns (t : ℕ) :
    txOns t = onsIter tK gOns (1 / 4) 1 (pt 3) t :=
  eq_onsIter_of_isONSRun hK_compact hKcvxOns (show (0 : ℝ) < 1 by norm_num)
    gOns (1 / 4) rfl hrunOns t

/-- Clamped iterate values through uniqueness. -/
example : onsIter tK gOns (1 / 4) 1 (pt 3) 0 = pt 3 := by
  have h := heqOns 0
  have ht : txOns 0 = pt 3 := rfl
  rw [← h, ht]

example : onsIter tK gOns (1 / 4) 1 (pt 3) 1 = pt 3 := by
  have h := heqOns 1
  have ht : txOns 1 = pt 3 := rfl
  rw [← h, ht]

example : onsIter tK gOns (1 / 4) 1 (pt 3) 2 = pt 3 := by
  have h := heqOns 2
  have ht : txOns 2 = pt 3 := rfl
  rw [← h, ht]

/-- Gram values through the elliptical identity. -/
private theorem hgramOns_eq (t : ℕ) :
    onsGram tK gOns (1 / 4) 1 (pt 3) t = tgramOns t := by
  have h := onsGram_eq_ellipticalGram tK gOns (1 / 4) 1 (pt 3) t
  have heq : (fun s => WithLp.ofLp
      (gOns s (onsIter tK gOns (1 / 4) 1 (pt 3) s)))
      = (fun s => WithLp.ofLp (tgOns s)) := rfl
  rw [h, heq]
  rfl

example : onsGram tK gOns (1 / 4) 1 (pt 3) 0 =
    (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [hgramOns_eq]
  exact ellipticalGram_zero _ _

example (w : Fin 1 → ℝ) :
    onsGram tK gOns (1 / 4) 1 (pt 3) 1 *ᵥ w = ![10 / 9 * w 0] := by
  rw [hgramOns_eq, hAmulOns]
  have hdd : ddOns 1 = 10 / 9 := by
    simp [ddOns]
    norm_num
  rw [hdd]

example (w : Fin 1 → ℝ) :
    onsGram tK gOns (1 / 4) 1 (pt 3) 2 *ᵥ w = ![11 / 9 * w 0] := by
  rw [hgramOns_eq, hAmulOns]
  have hdd : ddOns 2 = 11 / 9 := by
    simp [ddOns]
    norm_num
  rw [hdd]

/-- Feasibility of the clamped iterates. -/
example (t : ℕ) : onsIter tK gOns (1 / 4) 1 (pt 3) t ∈ tK :=
  onsIter_mem hK_compact (show (0 : ℝ) < 1 by norm_num) gOns (1 / 4)
    hmem3Ons t

/-- The round-zero Newton coordinate lies outside the set (clamped). -/
example : (WithLp.ofLp (tnewtonOns 0)) 0 = 21 / 5 := by
  have hof : WithLp.ofLp (tgOns 0) = ![-1 / 3] := rfl
  have otx : WithLp.ofLp (txOns 0) = ![3] := rfl
  have hγinv : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
  have hdd1 : ddOns 1 = 10 / 9 := by
    simp [ddOns]
    norm_num
  have hN : WithLp.ofLp (tnewtonOns 0)
      = ![3] - (4 : ℝ) • ![(-1 / 3) / ddOns 1] := by
    simp only [tnewtonOns, WithLp.ofLp_sub, WithLp.ofLp_smul, otx, hof,
      hNewton_dirOns, hγinv]
  have hcoord : (WithLp.ofLp (tnewtonOns 0)) 0
      = 3 - 4 * ((-1 / 3) / ddOns 1) := by
    rw [hN]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
  rw [hcoord, hdd1]
  norm_num

example : (3 : ℝ) < (WithLp.ofLp (tnewtonOns 0)) 0 := by
  have h : (WithLp.ofLp (tnewtonOns 0)) 0 = 21 / 5 := by
    have hof : WithLp.ofLp (tgOns 0) = ![-1 / 3] := rfl
    have otx : WithLp.ofLp (txOns 0) = ![3] := rfl
    have hγinv : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
    have hdd1 : ddOns 1 = 10 / 9 := by
      simp [ddOns]
      norm_num
    have hN : WithLp.ofLp (tnewtonOns 0)
        = ![3] - (4 : ℝ) • ![(-1 / 3) / ddOns 1] := by
      simp only [tnewtonOns, WithLp.ofLp_sub, WithLp.ofLp_smul, otx, hof,
        hNewton_dirOns, hγinv]
    have hcoord : (WithLp.ofLp (tnewtonOns 0)) 0
        = 3 - 4 * ((-1 / 3) / ddOns 1) := by
      rw [hN]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
    rw [hcoord, hdd1]
    norm_num
  rw [h]
  norm_num

/-- Example-dependent subgradients on bits: `-1 / 3` on `0`, `2 / 3` on `1`. -/
noncomputable def gMeas : EuclideanSpace ℝ (Fin 1) → Fin 2 →
    EuclideanSpace ℝ (Fin 1) :=
  fun _ z => pt ((z : ℝ) - 1 / 3)

/-- Coordinate example process on bit sequences. -/
noncomputable def zCoord : ℕ → (ℕ → Fin 2) → Fin 2 := fun t ω => ω t

private theorem hMeas_pt : Measurable (pt : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  have hvec : Measurable fun r : ℝ => (![r] : Fin 1 → ℝ) := by
    apply Measurable.of_eval
    intro i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have heq : (fun r : ℝ => (![r] : Fin 1 → ℝ) 0) = fun r => r := by
      funext r
      rfl
    rw [heq]
    exact measurable_id
  have hpt : (pt : ℝ → EuclideanSpace ℝ (Fin 1))
      = fun r => WithLp.toLp 2 (![r] : Fin 1 → ℝ) := rfl
  rw [hpt]
  exact (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp hvec

private theorem hgMeas : Measurable (Function.uncurry gMeas) := by
  show Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 2 =>
    pt ((p.2 : ℝ) - 1 / 3)
  have hz : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 2 =>
      (p.2 : ℝ) :=
    (measurable_of_finite fun z : Fin 2 => (z : ℝ)).comp measurable_snd
  have hsub : Measurable fun p : EuclideanSpace ℝ (Fin 1) × Fin 2 =>
      (p.2 : ℝ) - 1 / 3 :=
    hz.sub_const (1 / 3)
  exact hMeas_pt.comp hsub

/-- Past-measurability of the Gram process on the coordinate process. -/
example : Measurable[pastSigma zCoord 1]
    (fun ω => onsGram tK (fun s x => gMeas x (zCoord s ω)) (1 / 4) 1
      (pt 2) 1) :=
  measurable_onsGram_past hKcvxOns hgMeas (1 / 4) 1 (pt 2) 1

/-- Past-measurability of the iterate process on the coordinate process. -/
example : Measurable[pastSigma zCoord 1]
    (fun ω => onsIter tK (fun s x => gMeas x (zCoord s ω)) (1 / 4) 1
      (pt 2) 1) :=
  measurable_onsIter_past hKcvxOns hgMeas (1 / 4) 1 (pt 2) 1

/-- Two bit sequences differing at time zero. -/
noncomputable def wSeqA : ℕ → Fin 2 := fun _ => 0

noncomputable def wSeqB : ℕ → Fin 2 := fun t => if t = 0 then 1 else 0

private theorem hGramA : (onsGram tK (fun s x => gMeas x (zCoord s wSeqA))
    (1 / 4) 1 (pt 2) 1) 0 0 = 10 / 9 := by
  have hgram : onsGram tK (fun s x => gMeas x (zCoord s wSeqA)) (1 / 4) 1
      (pt 2) 1
      = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        Matrix.vecMulVec ![-1 / 3] ![-1 / 3] := by
    simp only [onsGram, onsState, gMeas, zCoord, wSeqA, pt,
      WithLp.ofLp_toLp]
    congr 1
    congr 1
    · congr 1
      norm_num
    · congr 1
      norm_num
  rw [hgram]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.vecMulVec_apply, Matrix.cons_val_zero]
  norm_num

private theorem hGramB : (onsGram tK (fun s x => gMeas x (zCoord s wSeqB))
    (1 / 4) 1 (pt 2) 1) 0 0 = 13 / 9 := by
  have hgram : onsGram tK (fun s x => gMeas x (zCoord s wSeqB)) (1 / 4) 1
      (pt 2) 1
      = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        Matrix.vecMulVec ![2 / 3] ![2 / 3] := by
    simp only [onsGram, onsState, gMeas, zCoord, wSeqB, pt,
      WithLp.ofLp_toLp]
    congr 1
    congr 1
    · congr 1
      simp
      norm_num
    · congr 1
      simp
      norm_num
  rw [hgram]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.vecMulVec_apply, Matrix.cons_val_zero]
  norm_num

/-- The Gram process is non-constant on the coordinate process. -/
example : onsGram tK (fun s x => gMeas x (zCoord s wSeqA)) (1 / 4) 1
    (pt 2) 1
    ≠ onsGram tK (fun s x => gMeas x (zCoord s wSeqB)) (1 / 4) 1
      (pt 2) 1 := by
  intro hcon
  have hA := hGramA
  have hB := hGramB
  rw [hcon] at hA
  rw [hA] at hB
  norm_num at hB

#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.onsState
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.onsIter
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.onsGram
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.onsGram_eq_ellipticalGram
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.isONSRun_onsIter
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.onsIter_mem
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.eq_onsIter_of_isONSRun
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.measurable_onsGram_past
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.measurable_onsIter_past
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.integral_risk_ons_average_le
#print axioms CSLibExt.MachineLearning.OnlineNewtonToBatch.measureReal_risk_ons_average_gt_le
#print axioms
  CSLibExt.MachineLearning.OnlineNewtonToBatch.measureReal_risk_ons_average_gt_le_zero_one

end CSLibExt.MachineLearning.OnlineNewtonToBatchTests
