/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OnlineNewtonStep
import Mathlib.Algebra.Order.Star.Real

open scoped InnerProductSpace
open scoped Matrix

/-!
# Online Newton Step tests

Concrete checks of the Online Newton Step regret bound in one dimension:
quadratic-form evaluation, an explicit generalized projection with the
non-expansiveness inequality and existence, and a two-round run on the
logarithmic loss whose realized regret is checked against the explicit bound.
-/

namespace Cslib.MachineLearning.OnlineNewtonStepTests

open Cslib.MachineLearning.LinearBandit
open Cslib.MachineLearning.OnlineNewtonStep

/-- Point of the one-dimensional Euclidean space with coordinate `r`. -/
noncomputable def pt (r : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![r]

/-- Constant gradient sequence at `-1 / 3`, the slope of `-log` at `3`. -/
noncomputable def tg : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => pt (-1 / 3)

/-- Constant play sequence at the boundary point `3`. -/
noncomputable def tx : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => pt 3

/-- Test losses: `-log` of the coordinate at every round. -/
noncomputable def tf : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ z => -Real.log ((WithLp.ofLp z) 0)

/-- Test decision set: the unit ball around `2`, i.e. coordinates in `[1, 3]`. -/
noncomputable def tK : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall (pt 2) 1

/-- Gram diagonal value after `n` rank-one updates of `(-1 / 3) ^ 2` on seed `1`. -/
noncomputable def dd (n : ℕ) : ℝ := 1 + (n : ℝ) / 9

/-- The Gram matrices of the test run: seed `1` plus `n` rank-one updates. -/
noncomputable def tgram (n : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ellipticalGram ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun s => WithLp.ofLp (tg s)) n

/-- The Newton point before projection at round `t`, with `γ = 1 / 4`. -/
noncomputable def tnewton (t : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  tx t - ((1 / 4 : ℝ))⁻¹ • WithLp.toLp 2 ((tgram (t + 1))⁻¹ *ᵥ WithLp.ofLp (tg t))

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

private theorem coord_pt_sub (r s : ℝ) :
    (WithLp.ofLp (pt r - pt s)) 0 = r - s := rfl

private theorem coord_sub_pt (z : EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    (WithLp.ofLp (z - pt s)) 0 = (WithLp.ofLp z) 0 - s := rfl

/-- The quadratic form on a concrete diagonal matrix and vector. -/
example : quadForm (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) = 18 := by
  simp only [quadForm, pt, WithLp.ofLp_toLp, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_one, Matrix.cons_val_zero]
  norm_num

private theorem hA2_psd :
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosSemidef := by
  have hpd : (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro _
    norm_num
  exact hpd.posSemidef

private theorem hqdiag (v : EuclideanSpace ℝ (Fin 1)) :
    quadForm (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) v
      = 2 * ((WithLp.ofLp v) 0) ^ 2 := by
  simp only [quadForm, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one]
  ring

private theorem hmem0 : pt 0 ∈ Metric.closedBall (pt 0) 1 := by
  rw [Metric.mem_closedBall, dist_pt]
  norm_num

/-- An explicit generalized projection onto the unit interval. -/
private theorem hproj23 : IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) (pt 1) := by
  have hmem1 : pt 1 ∈ Metric.closedBall (pt 0) 1 := by
    rw [Metric.mem_closedBall, dist_pt]
    norm_num
  refine ⟨hmem1, ?_⟩
  intro z hz
  have hz0 : (WithLp.ofLp z) 0 ≤ 1 := by
    have h2 := (coord_mem_ball 0 z hz).2
    linarith
  rw [hqdiag, hqdiag, coord_pt_sub 1 3, coord_sub_pt z 3]
  have hsq : ((1 : ℝ) - 3) ^ 2 ≤ ((WithLp.ofLp z) 0 - 3) ^ 2 := by
    have h2 : (2 : ℝ) ≤ -((WithLp.ofLp z) 0 - 3) := by linarith [hz0]
    have h3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2 2
    rw [neg_sq] at h3
    have h4 : ((1 : ℝ) - 3) ^ 2 = (2 : ℝ) ^ 2 := by norm_num
    rw [h4]
    exact h3
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

example : IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) (pt 1) := hproj23

/-- Non-expansiveness on concrete numbers through the projection lemma. -/
example : (2 : ℝ) ≤ 18 := by
  have h := quadForm_le_of_isGenProj hA2_psd (convex_closedBall (pt 0) 1)
    hproj23 hmem0
  have hqv10 : quadForm (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
      (pt 1 - pt 0) = 2 := by
    rw [hqdiag, coord_pt_sub 1 0]
    norm_num
  have hqv30 : quadForm (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)))
      (pt 3 - pt 0) = 18 := by
    rw [hqdiag, coord_pt_sub 3 0]
    norm_num
  rw [hqv10, hqv30] at h
  exact h

/-- Existence of a generalized projection on a compact interval. -/
example : ∃ x, IsGenProj (Metric.closedBall (pt 0) 1)
    (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) (pt 3) x :=
  exists_isGenProj _ (isCompact_closedBall (pt 0) 1) ⟨pt 0, hmem0⟩ (pt 3)

private theorem hmem3 : pt 3 ∈ tK := by
  have h : pt 3 ∈ Metric.closedBall (pt 2) 1 := by
    rw [Metric.mem_closedBall, dist_pt]
    norm_num
  exact h

private theorem hAmul (n : ℕ) (w : Fin 1 → ℝ) :
    tgram n *ᵥ w = ![dd n * w 0] := by
  have hop : ∀ c : ℝ, ∀ u : Fin 1 → ℝ, MulOpposite.op c • u = c • u := by
    intro c u
    simp
  have hgram : tgram n
      = (1 : ℝ) • 1 + ∑ s ∈ Finset.range n, Matrix.vecMulVec ![-1 / 3] ![-1 / 3] :=
    rfl
  rw [hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.sum_mulVec]
  ext i
  rw [Subsingleton.elim i 0]
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.vecMulVec_mulVec, hop,
    dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, Pi.smul_apply,
    smul_eq_mul]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, dd]
  ring

private theorem hseed : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (show (0 : ℝ) < 1 by norm_num)

private theorem hdd_pos (n : ℕ) : 0 < dd n := by
  simp only [dd]
  positivity

private theorem hNewton_dir (n : ℕ) :
    (tgram n)⁻¹ *ᵥ ![-1 / 3] = ![(-1 / 3) / dd n] := by
  have hdd_ne : dd n ≠ 0 := ne_of_gt (hdd_pos n)
  have hAv : tgram n *ᵥ ![(-1 / 3) / dd n] = ![-1 / 3] := by
    rw [hAmul]
    ext i
    rw [Subsingleton.elim i 0]
    simp only [Matrix.cons_val_zero]
    field_simp
  have hdet : IsUnit (tgram n).det :=
    (ellipticalGram_posDef hseed _ n).det_pos.ne'.isUnit
  conv_lhs => rw [← hAv]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private theorem hqform (n : ℕ) (v : EuclideanSpace ℝ (Fin 1)) :
    quadForm (tgram n) v = dd n * ((WithLp.ofLp v) 0) ^ 2 := by
  simp only [quadForm]
  rw [hAmul]
  simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
  ring

private theorem hgen (t : ℕ) :
    IsGenProj tK (tgram (t + 1)) (tnewton t) (pt 3) := by
  have hof : WithLp.ofLp (tg t) = ![-1 / 3] := rfl
  have otx : WithLp.ofLp (tx t) = ![3] := rfl
  have op3 : WithLp.ofLp (pt 3) = ![3] := rfl
  have hγinv : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
  have hN : WithLp.ofLp (tnewton t)
      = ![3] - (4 : ℝ) • ![(-1 / 3) / dd (t + 1)] := by
    simp only [tnewton, WithLp.ofLp_sub, WithLp.ofLp_smul, otx, hof, hNewton_dir,
      hγinv]
  have hLc : (WithLp.ofLp (pt 3 - tnewton t)) 0
      = 4 * ((-1 / 3) / dd (t + 1)) := by
    rw [WithLp.ofLp_sub, op3, hN]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hRc : ∀ z : EuclideanSpace ℝ (Fin 1),
      (WithLp.ofLp (z - tnewton t)) 0
        = (WithLp.ofLp z) 0 - 3 + 4 * ((-1 / 3) / dd (t + 1)) := by
    intro z
    rw [WithLp.ofLp_sub, hN]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    ring
  have hdd : 0 < dd (t + 1) := hdd_pos _
  have hc_neg : 4 * ((-1 / 3) / dd (t + 1)) < 0 := by
    have hneg : (-1 / 3) / dd (t + 1) < 0 := by
      rw [div_eq_mul_inv]
      exact mul_neg_of_neg_of_pos (by norm_num) (inv_pos.mpr hdd)
    linarith
  refine ⟨hmem3, ?_⟩
  intro z hz
  have hzK : z ∈ Metric.closedBall (pt 2) 1 := hz
  have hz0 : (WithLp.ofLp z) 0 ≤ 3 := by
    have h2 := (coord_mem_ball 2 z hzK).2
    linarith
  have hle : (WithLp.ofLp (z - tnewton t)) 0
      ≤ (WithLp.ofLp (pt 3 - tnewton t)) 0 := by
    rw [hLc, hRc]
    linarith [hz0]
  have hsq : ((WithLp.ofLp (pt 3 - tnewton t)) 0) ^ 2
      ≤ ((WithLp.ofLp (z - tnewton t)) 0) ^ 2 := by
    have h1 : 0 ≤ -((WithLp.ofLp (pt 3 - tnewton t)) 0) := by
      rw [hLc]
      linarith [hc_neg]
    have h2 : -((WithLp.ofLp (pt 3 - tnewton t)) 0)
        ≤ -((WithLp.ofLp (z - tnewton t)) 0) := by
      linarith [hle]
    have h3 := pow_le_pow_left₀ h1 h2 2
    rwa [neg_sq, neg_sq] at h3
  rw [hqform, hqform]
  exact mul_le_mul_of_nonneg_left hsq hdd.le

/-- The constant boundary run is an Online Newton Step run. -/
private theorem hrun : IsONSRun tK (1 / 4) 1 tg tx := by
  refine ⟨hmem3, ?_⟩
  intro t
  exact hgen t

example : IsONSRun tK (1 / 4) 1 tg tx := hrun

/-- First-order (subgradient) condition for the logarithmic test loss. -/
private theorem hsub_all :
    ∀ t, ∀ z ∈ tK, tf t (tx t) + ⟪tg t, z - tx t⟫_ℝ ≤ tf t z := by
  intro t z hz
  have hzK : z ∈ Metric.closedBall (pt 2) 1 := hz
  have hw : (0 : ℝ) < (WithLp.ofLp z) 0 := by linarith [(coord_mem_ball 2 z hzK).1]
  have hinner : ⟪tg t, z - tx t⟫_ℝ = (-1 / 3) * ((WithLp.ofLp z) 0 - 3) := by
    rw [inner_eq_dot]
    simp only [tg, tx, pt, WithLp.ofLp_toLp, WithLp.ofLp_sub, Pi.sub_apply,
      dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero]
  have hftx : tf t (tx t) = -Real.log 3 := by
    simp only [tf, tx, pt, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  have hfz : tf t z = -Real.log ((WithLp.ofLp z) 0) := rfl
  rw [hftx, hinner, hfz]
  have hlog := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < (WithLp.ofLp z) 0 / 3 by positivity)
  rw [Real.log_div (ne_of_gt hw) (by norm_num)] at hlog
  linarith

example : ∀ t, ∀ z ∈ tK, tf t (tx t) + ⟪tg t, z - tx t⟫_ℝ ≤ tf t z := hsub_all

/-- Exp-concavity of the logarithmic test loss. -/
private theorem hexp_all :
    ∀ t, ConcaveOn ℝ tK fun z => Real.exp (-(1 * tf t z)) := by
  intro t
  have hKcvx : Convex ℝ tK := convex_closedBall (pt 2) 1
  have hexp_eq : ∀ z ∈ tK, Real.exp (-(1 * tf t z)) = (WithLp.ofLp z) 0 := by
    intro z hz
    have hzK : z ∈ Metric.closedBall (pt 2) 1 := hz
    have hw : (0 : ℝ) < (WithLp.ofLp z) 0 := by linarith [(coord_mem_ball 2 z hzK).1]
    have hfz : tf t z = -Real.log ((WithLp.ofLp z) 0) := rfl
    rw [hfz]
    have h1 : (1 : ℝ) * -Real.log ((WithLp.ofLp z) 0)
        = -Real.log ((WithLp.ofLp z) 0) := by ring
    rw [h1, neg_neg, Real.exp_log hw]
  refine ⟨hKcvx, ?_⟩
  intro x hx y hy a b ha hb hab
  have e1 : (fun z => Real.exp (-(1 * tf t z))) x = (WithLp.ofLp x) 0 :=
    hexp_eq x hx
  have e2 : (fun z => Real.exp (-(1 * tf t z))) y = (WithLp.ofLp y) 0 :=
    hexp_eq y hy
  have e3 : (fun z => Real.exp (-(1 * tf t z))) (a • x + b • y)
      = (WithLp.ofLp (a • x + b • y)) 0 :=
    hexp_eq _ (hKcvx hx hy ha hb hab)
  rw [e1, e2, e3]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, le_rfl]

example : ∀ t, ConcaveOn ℝ tK fun z => Real.exp (-(1 * tf t z)) := hexp_all

private theorem hG_all : ∀ t, ‖tg t‖ ≤ 1 := by
  intro t
  have hsq : ‖tg t‖ ^ 2 ≤ (1 / 3) ^ 2 := by
    rw [norm_sq_fin1]
    have hof : WithLp.ofLp (tg t) = ![-1 / 3] := rfl
    rw [hof]
    simp only [Matrix.cons_val_zero]
    norm_num
  have habs : |‖tg t‖| ≤ 1 / 3 := abs_le_of_sq_le_sq hsq (by norm_num)
  rw [abs_of_nonneg (norm_nonneg _)] at habs
  linarith

private theorem hKb_all : Bornology.IsBounded tK :=
  Metric.isBounded_closedBall

private theorem hD_all : Metric.diam tK ≤ 2 := by
  have h2 : tK = Metric.closedBall (pt 2) 1 := rfl
  have h : Metric.diam (Metric.closedBall (pt 2) 1) ≤ 2 * 1 :=
    Metric.diam_closedBall (by norm_num)
  rw [h2]
  linarith [h]

/-- Realized regret over two rounds against the explicit bound. -/
example : ∑ t ∈ Finset.range 2, (tf t (tx t) - tf t (pt 2))
    ≤ 2 * Real.log 3 + 1 / 2 := by
  have hα : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1 / 4 := by norm_num
  have hε : (0 : ℝ) < 1 := by norm_num
  have hγα : 2 * (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hγGD : 2 * (1 / 4 : ℝ) * (1 * 2) ≤ 1 := by norm_num
  have hu : pt 2 ∈ tK := by
    have h : pt 2 ∈ Metric.closedBall (pt 2) 1 := by
      rw [Metric.mem_closedBall, dist_pt]
      norm_num
    exact h
  have hreg := ons_regret_le hα hγ hε hexp_all hKb_all hD_all hsub_all hG_all
    hγα hγGD hrun hu 2
  have h2eq : (2 : ℕ) = 1 + 1 := rfl
  have e0 : tf 0 (tx 0) - tf 0 (pt 2) = -Real.log 3 + Real.log 2 := by
    have a : tf 0 (tx 0) = -Real.log 3 := by
      simp only [tf, tx, pt, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    have b : tf 0 (pt 2) = -Real.log 2 := by
      simp only [tf, pt, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [a, b]
    ring
  have e1 : tf 1 (tx 1) - tf 1 (pt 2) = -Real.log 3 + Real.log 2 := by
    have a : tf 1 (tx 1) = -Real.log 3 := by
      simp only [tf, tx, pt, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    have b : tf 1 (pt 2) = -Real.log 2 := by
      simp only [tf, pt, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [a, b]
    ring
  have hsum : ∑ t ∈ Finset.range 2, (tf t (tx t) - tf t (pt 2))
      = 2 * Real.log (2 / 3) := by
    simp only [h2eq]
    rw [Finset.sum_range_succ, Finset.sum_range_one, e0, e1,
      Real.log_div (show (2 : ℝ) ≠ 0 by norm_num) (show (3 : ℝ) ≠ 0 by norm_num)]
    ring
  have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
  have hbound : (Fintype.card (Fin 1) : ℝ) / (2 * (1 / 4 : ℝ)) *
      Real.log (1 + ((2 : ℕ) : ℝ) * (1 : ℝ) ^ 2 / 1) +
      (1 / 4 : ℝ) * 1 * (2 : ℝ) ^ 2 / 2 = 2 * Real.log 3 + 1 / 2 := by
    rw [hcard]
    norm_num
  rw [hsum] at hreg
  rw [hsum]
  exact hreg.trans_eq hbound

#print axioms Cslib.MachineLearning.OnlineNewtonStep.exists_isGenProj
#print axioms Cslib.MachineLearning.OnlineNewtonStep.quadForm_le_of_isGenProj
#print axioms Cslib.MachineLearning.OnlineNewtonStep.ons_regret_le
#print axioms Cslib.MachineLearning.OnlineNewtonStep.ons_regret_le_hazan

end Cslib.MachineLearning.OnlineNewtonStepTests
