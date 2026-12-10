/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Lassosum: the LASSO from summary statistics with a shrunk reference LD matrix

For finite real data with penalty weight `lam ≥ 0` and shrinkage weight `0 < s < 1`, shrinking
the reference-panel Gram matrix toward the identity gives a positive definite matrix. The
summary-statistic objective is then a residual LASSO objective up to an additive constant, has
the displayed elastic-net expansion, is strictly convex, and has exactly one global minimizer,
the polygenic-score weights. The reference panel need not have full column rank, and the
marginal-correlation vector is arbitrary.

This module declares `lassoObjective`, `summaryObjective` and `shrunkLD`, and proves
`lassosum_summary_statistics`.

Source: T. S. H. Mak, R. M. Porsch, S. W. Choi, X. Zhou and P. C. Sham,
"Polygenic scores via penalized regression on summary statistics", Genetic Epidemiology
41 (2017), 469–480, https://doi.org/10.1002/gepi.22050, equations (1)–(8) and the accompanying
proof in the preprint version. The strict convexity of the summary objective and its unique
global minimizer are derived here.
-/

@[expose] public section

namespace WantedExt.Biology.LassosumWanted

open scoped BigOperators

/-- LASSO residual sum of squares with penalty weight `lam`. -/
noncomputable def lassoObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  dotProduct (y - X.mulVec β) (y - X.mulVec β) + 2 * lam * ∑ j, |β j|

/-- The summary-statistic LASSO objective `c + βᵀ R β − 2 βᵀ r + 2 lam ∑ j, |β j|`, retaining the
response sum of squares `c`. -/
noncomputable def summaryObjective {p : ℕ} (c : ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (r : Fin p → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  c + dotProduct β (R.mulVec β) - 2 * dotProduct β r + 2 * lam * ∑ j, |β j|

/-- Reference-panel Gram matrix shrunk toward the identity with weight `s`. -/
noncomputable def shrunkLD {m p : ℕ} (Xr : Matrix (Fin m) (Fin p) ℝ) (s : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (1 - s) • (Xr.transpose * Xr) + s • (1 : Matrix (Fin p) (Fin p) ℝ)

private theorem quad_left {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) :
    dotProduct β ((X.transpose * X).mulVec β) =
      dotProduct (X.mulVec β) (X.mulVec β) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem lin_left {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (β : Fin p → ℝ) :
    dotProduct β (X.transpose.mulVec y) = dotProduct (X.mulVec β) y := by
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem lassoObjective_eq_summary {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (β : Fin p → ℝ) :
    lassoObjective X y lam β =
      summaryObjective (dotProduct y y) (X.transpose * X) (X.transpose.mulVec y) lam β := by
  simp only [lassoObjective, summaryObjective, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm y (X.mulVec β), ← quad_left, ← lin_left]
  ring

private theorem gram_posSemidef {m p : ℕ} (Xr : Matrix (Fin m) (Fin p) ℝ) :
    (Xr.transpose * Xr).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Xr
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private theorem shrunkLD_posDef {m p : ℕ} (Xr : Matrix (Fin m) (Fin p) ℝ) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) : (shrunkLD Xr s).PosDef := by
  have h1 : ((1 - s) • (Xr.transpose * Xr)).PosSemidef :=
    (gram_posSemidef Xr).smul (by linarith)
  have h2 : (s • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hs0
  exact Matrix.PosDef.posSemidef_add h1 h2

private theorem shrunkLD_quad {m p : ℕ} (Xr : Matrix (Fin m) (Fin p) ℝ) (s : ℝ)
    (β : Fin p → ℝ) :
    dotProduct β ((shrunkLD Xr s).mulVec β) =
      (1 - s) * dotProduct β ((Xr.transpose * Xr).mulVec β) + s * dotProduct β β := by
  simp only [shrunkLD, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

private theorem posDef_transpose_eq {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.PosDef) : R.transpose = R := by
  have h := hR.isHermitian
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

private theorem quad_symm {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ) (hRs : R.transpose = R)
    (x y : Fin p → ℝ) :
    dotProduct x (R.mulVec y) = dotProduct y (R.mulVec x) := by
  conv_lhs => rw [← hRs]
  exact Matrix.dotProduct_transpose_mulVec R x y

private theorem quad_expand {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hRs : R.transpose = R) (x y : Fin p → ℝ) (a b : ℝ) :
    dotProduct (a • x + b • y) (R.mulVec (a • x + b • y)) =
      a ^ 2 * dotProduct x (R.mulVec x)
        + 2 * a * b * dotProduct x (R.mulVec y)
        + b ^ 2 * dotProduct y (R.mulVec y) := by
  have hsymm : dotProduct y (R.mulVec x) = dotProduct x (R.mulVec y) :=
    quad_symm R hRs y x
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hsymm]
  ring

private theorem quad_sub {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hRs : R.transpose = R) (x y : Fin p → ℝ) :
    dotProduct (x - y) (R.mulVec (x - y)) =
      dotProduct x (R.mulVec x) - 2 * dotProduct x (R.mulVec y)
        + dotProduct y (R.mulVec y) := by
  have hsymm : dotProduct y (R.mulVec x) = dotProduct x (R.mulVec y) :=
    quad_symm R hRs y x
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
  rw [hsymm]
  ring

private theorem summaryObjective_strictConvexOn {p : ℕ} (c : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (r : Fin p → ℝ) (lam : ℝ)
    (hR : R.PosDef) (hlam : 0 ≤ lam) :
    StrictConvexOn ℝ Set.univ (summaryObjective c R r lam) := by
  have hRs : R.transpose = R := posDef_transpose_eq R hR
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hQ : dotProduct (a • x + b • y) (R.mulVec (a • x + b • y))
      = a * dotProduct x (R.mulVec x) + b * dotProduct y (R.mulVec y)
        - a * b * dotProduct (x - y) (R.mulVec (x - y)) := by
    rw [quad_expand R hRs x y a b, quad_sub R hRs x y]
    have hab' : b = 1 - a := by linarith
    subst hab'
    ring
  have hL : dotProduct (a • x + b • y) r
      = a * dotProduct x r + b * dotProduct y r := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hpen : ∑ j, |(a • x + b • y) j|
      ≤ a * (∑ j, |x j|) + b * (∑ j, |y j|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have hj : (a • x + b • y) j = a * x j + b * y j := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hj]
    calc |a * x j + b * y j| ≤ |a * x j| + |b * y j| := abs_add_le _ _
      _ = a * |x j| + b * |y j| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hD : 0 < dotProduct (x - y) (R.mulVec (x - y)) := by
    have h := hR.dotProduct_mulVec_pos hxy0
    rwa [star_trivial] at h
  have hab2 : 0 < a * b * dotProduct (x - y) (R.mulVec (x - y)) :=
    mul_pos (mul_pos ha hb) hD
  have hlam2 : (0 : ℝ) ≤ 2 * lam := by linarith
  have hpen2 : 2 * lam * (∑ j, |(a • x + b • y) j|)
      ≤ 2 * lam * (a * (∑ j, |x j|) + b * (∑ j, |y j|)) :=
    mul_le_mul_of_nonneg_left hpen hlam2
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  simp only [summaryObjective]
  rw [hQ, hL]
  simp only [smul_eq_mul]
  linarith [hpen2, hab2, hc]

private theorem dotProduct_sq_le {p : ℕ} (β r : Fin p → ℝ) :
    (dotProduct β r) ^ 2 ≤ (dotProduct β β) * (dotProduct r r) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β r
  simp only [dotProduct] at h ⊢
  simpa only [pow_two] using h

private theorem dotProduct_self_nonneg {p : ℕ} (β : Fin p → ℝ) :
    0 ≤ dotProduct β β := by
  simp only [dotProduct]
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg (β i)

private theorem norm_le_sqrt_dotProduct {p : ℕ} (β : Fin p → ℝ) (T : ℝ)
    (hT : dotProduct β β ≤ T) (hT0 : 0 ≤ T) : ‖β‖ ≤ Real.sqrt T := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg T)]
  intro j
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg T)
  rw [Real.sq_sqrt hT0]
  calc (β j) ^ 2 = β j * β j := by ring
    _ ≤ dotProduct β β := by
        have h := Finset.single_le_sum (fun i _ => mul_self_nonneg (β i))
          (Finset.mem_univ j)
        simpa [dotProduct] using h
    _ ≤ T := hT

private theorem summaryObjective_continuous {p : ℕ} (c : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (r : Fin p → ℝ) (lam : ℝ) :
    Continuous (summaryObjective c R r lam) := by
  unfold summaryObjective
  fun_prop

private theorem summaryObjective_existsUnique_min {p : ℕ} (c : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (r : Fin p → ℝ) (lam s : ℝ)
    (hR : R.PosDef) (hlam : 0 ≤ lam) (hs0 : 0 < s)
    (hQge : ∀ β : Fin p → ℝ, s * dotProduct β β ≤ dotProduct β (R.mulVec β)) :
    ∃! βhat : Fin p → ℝ,
      ∀ β : Fin p → ℝ,
        summaryObjective c R r lam βhat ≤ summaryObjective c R r lam β := by
  have hcont : Continuous (summaryObjective c R r lam) :=
    summaryObjective_continuous c R r lam
  have hstrict : StrictConvexOn ℝ Set.univ (summaryObjective c R r lam) :=
    summaryObjective_strictConvexOn c R r lam hR hlam
  have hK : 0 ≤ dotProduct r r := dotProduct_self_nonneg r
  have hcoer : ∀ β : Fin p → ℝ,
      (s / 2) * dotProduct β β + (c - 2 * dotProduct r r / s)
        ≤ summaryObjective c R r lam β := by
    intro β
    have hCS : (dotProduct β r) ^ 2 ≤ (dotProduct β β) * (dotProduct r r) :=
      dotProduct_sq_le β r
    have ht := dotProduct_self_nonneg β
    have hUV : (2 : ℝ) * |dotProduct β r|
        ≤ (s / 2) * dotProduct β β + 2 * dotProduct r r / s := by
      have hsq : ((2 : ℝ) * |dotProduct β r|) ^ 2
          ≤ ((s / 2) * dotProduct β β + 2 * dotProduct r r / s) ^ 2 := by
        have h1 : ((2 : ℝ) * |dotProduct β r|) ^ 2
            = 4 * ((dotProduct β r) ^ 2) := by
          rw [mul_pow, sq_abs]; ring
        have h2 : (4 : ℝ) * ((dotProduct β r) ^ 2)
            ≤ 4 * (dotProduct β β * dotProduct r r) :=
          mul_le_mul_of_nonneg_left hCS (by norm_num)
        have h3 : (4 : ℝ) * (dotProduct β β * dotProduct r r)
            ≤ ((s / 2) * dotProduct β β + 2 * dotProduct r r / s) ^ 2 := by
          have hsq2 : ((s / 2) * dotProduct β β + 2 * dotProduct r r / s) ^ 2
                - 4 * (dotProduct β β * dotProduct r r)
              = ((s / 2) * dotProduct β β - 2 * dotProduct r r / s) ^ 2 := by
            have hs0' : s ≠ 0 := ne_of_gt hs0
            field_simp
            ring
          have hnn := sq_nonneg ((s / 2) * dotProduct β β - 2 * dotProduct r r / s)
          linarith
        linarith [h1, h2, h3]
      have hU : (0 : ℝ) ≤ (s / 2) * dotProduct β β + 2 * dotProduct r r / s := by
        positivity
      have h := abs_le_of_sq_le_sq hsq hU
      rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |dotProduct β r|)] at h
    have hpen0 : (0 : ℝ) ≤ 2 * lam * (∑ j, |β j|) :=
      mul_nonneg (mul_nonneg zero_le_two hlam)
        (Finset.sum_nonneg (fun j _ => abs_nonneg (β j)))
    have hQ := hQge β
    have h2L : 2 * dotProduct β r ≤ (s / 2) * dotProduct β β + 2 * dotProduct r r / s := by
      linarith [hUV, le_abs_self (dotProduct β r)]
    simp only [summaryObjective]
    linarith [hQ, h2L, hpen0]
  have hf0 : summaryObjective c R r lam 0 = c := by simp [summaryObjective]
  have hsub : ∀ β : Fin p → ℝ,
      summaryObjective c R r lam β ≤ summaryObjective c R r lam 0 →
        dotProduct β β ≤ 4 * dotProduct r r / s ^ 2 := by
    intro β hβ
    have h1 := hcoer β
    rw [hf0] at hβ
    have hs2 : (0 : ℝ) < s / 2 := by linarith
    have h2 : dotProduct β β ≤ (2 * dotProduct r r / s) / (s / 2) := by
      rw [le_div_iff₀ hs2]
      linarith [h1, hβ]
    calc dotProduct β β ≤ (2 * dotProduct r r / s) / (s / 2) := h2
      _ = 4 * dotProduct r r / s ^ 2 := by
          have hs0' : s ≠ 0 := ne_of_gt hs0
          field_simp
          ring
  have hT0 : (0 : ℝ) ≤ 4 * dotProduct r r / s ^ 2 := by positivity
  have hbdd : Bornology.IsBounded
      {β | summaryObjective c R r lam β ≤ summaryObjective c R r lam 0} := by
    have hsub' : {β | summaryObjective c R r lam β ≤ summaryObjective c R r lam 0}
        ⊆ Metric.closedBall (0 : Fin p → ℝ)
          (Real.sqrt (4 * dotProduct r r / s ^ 2)) := by
      intro β hβ
      simp only [Set.mem_ofPred_eq] at hβ
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_sqrt_dotProduct β _ (hsub β hβ) hT0
    exact Metric.isBounded_closedBall.subset hsub'
  have hclosed : IsClosed
      {β | summaryObjective c R r lam β ≤ summaryObjective c R r lam 0} :=
    isClosed_le hcont continuous_const
  have hcompact : IsCompact
      {β | summaryObjective c R r lam β ≤ summaryObjective c R r lam 0} :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hne : {β | summaryObjective c R r lam β ≤ summaryObjective c R r lam 0}.Nonempty :=
    ⟨0, by rw [Set.mem_ofPred_eq]⟩
  obtain ⟨x, hxs, hxmin⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  have hglobal : ∀ β : Fin p → ℝ,
      summaryObjective c R r lam x ≤ summaryObjective c R r lam β := by
    intro β
    rcases le_total (summaryObjective c R r lam β) (summaryObjective c R r lam 0) with hβ | hβ
    · exact hxmin hβ
    · exact le_trans hxs hβ
  refine ⟨x, hglobal, fun y hy => ?_⟩
  exact hstrict.eq_of_isMinOn (fun _ _ => hy _) (fun _ _ => hglobal _)
    (Set.mem_univ y) (Set.mem_univ x)

open scoped MatrixOrder in
private theorem posDef_sqrt_transpose_mul {p : ℕ} (R : Matrix (Fin p) (Fin p) ℝ)
    (hR : R.PosDef) : (CFC.sqrt R).transpose * (CFC.sqrt R) = R := by
  have hWpsd : (CFC.sqrt R).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hsymm : (CFC.sqrt R).transpose = CFC.sqrt R := by
    have h := hWpsd.isHermitian
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h
  rw [hsymm]
  exact CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg

open scoped MatrixOrder in
private theorem summaryObjective_lasso_repr {p : ℕ} (c : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (r : Fin p → ℝ) (lam : ℝ) (hR : R.PosDef) :
    ∃ (W : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) (c0 : ℝ),
      W.transpose * W = R ∧ W.transpose.mulVec v = r ∧
        ∀ β : Fin p → ℝ,
          summaryObjective c R r lam β = lassoObjective W v lam β + c0 := by
  have hW : (CFC.sqrt R).transpose * (CFC.sqrt R) = R :=
    posDef_sqrt_transpose_mul R hR
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hWv : (CFC.sqrt R).transpose.mulVec ((CFC.sqrt R).mulVec (R⁻¹.mulVec r)) = r := by
    rw [Matrix.mulVec_mulVec, hW, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv R hdet, Matrix.one_mulVec]
  refine ⟨CFC.sqrt R, (CFC.sqrt R).mulVec (R⁻¹.mulVec r),
    c - dotProduct ((CFC.sqrt R).mulVec (R⁻¹.mulVec r))
      ((CFC.sqrt R).mulVec (R⁻¹.mulVec r)), hW, hWv, ?_⟩
  intro β
  have hlasso := lassoObjective_eq_summary (CFC.sqrt R)
    ((CFC.sqrt R).mulVec (R⁻¹.mulVec r)) lam β
  rw [hW, hWv] at hlasso
  rw [hlasso]
  simp only [summaryObjective]
  ring

private theorem shrunkLD_quad_ge {m p : ℕ} (Xr : Matrix (Fin m) (Fin p) ℝ) (s : ℝ)
    (hs1 : s < 1) (β : Fin p → ℝ) :
    s * dotProduct β β ≤ dotProduct β ((shrunkLD Xr s).mulVec β) := by
  have hAge : 0 ≤ dotProduct β ((Xr.transpose * Xr).mulVec β) := by
    have h := (gram_posSemidef Xr).dotProduct_mulVec_nonneg β
    rwa [star_trivial] at h
  rw [shrunkLD_quad]
  have hnn : (0 : ℝ) ≤ (1 - s) * dotProduct β ((Xr.transpose * Xr).mulVec β) :=
    mul_nonneg (by linarith) hAge
  linarith

/-- **lassosum: LASSO from summary statistics with a shrunk reference LD matrix.**
For finite real data, `lam ≥ 0` and `0 < s < 1`, shrinking the reference Gram matrix gives a
positive definite matrix. The summary objective is a residual LASSO objective up to a constant,
has the displayed elastic-net expansion, is strictly convex, and has exactly one global
minimizer, the polygenic-score weights. The reference panel need not have full column rank,
and the marginal-correlation vector `r` is arbitrary.

The first equality gives the ordinary LASSO expansion. For standardized data divided by
`√n`, `X.transpose * X` and `X.transpose.mulVec y` are the LD matrix and marginal correlations;
the dependence on the data is through these summaries up to the additive `dotProduct y y`.
Finite dimensions explicitly express the source's finite sample and SNP counts. Residual
squared Euclidean norms and the L1 penalty are written as dot products and sums of absolute
values. The constant in the LASSO representation is independent of `β`.

Source: T. S. H. Mak, R. M. Porsch, S. W. Choi, X. Zhou and P. C. Sham,
"Polygenic scores via penalized regression on summary statistics", Genetic Epidemiology
41 (2017), 469–480, https://doi.org/10.1002/gepi.22050, equations (1)–(8) and the accompanying
proof in the preprint version. The strict convexity of the summary objective and its unique
global minimizer are derived here. -/
public theorem lassosum_summary_statistics
    {n m p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (Xr : Matrix (Fin m) (Fin p) ℝ) (r : Fin p → ℝ) (lam s : ℝ)
    (hlam : 0 ≤ lam) (hs0 : 0 < s) (hs1 : s < 1) :
    let R := shrunkLD Xr s
    let f := summaryObjective (dotProduct y y) R r lam
    (∀ β : Fin p → ℝ,
      lassoObjective X y lam β =
        summaryObjective (dotProduct y y) (X.transpose * X) (X.transpose.mulVec y) lam β) ∧
    Matrix.PosDef R ∧
    (∃ (W : Matrix (Fin p) (Fin p) ℝ) (v : Fin p → ℝ) (c : ℝ),
      W.transpose * W = R ∧ W.transpose.mulVec v = r ∧
        ∀ β : Fin p → ℝ, f β = lassoObjective W v lam β + c) ∧
    (∀ β : Fin p → ℝ,
      f β = dotProduct y y + (1 - s) * dotProduct β ((Xr.transpose * Xr).mulVec β) -
        2 * dotProduct β r + s * dotProduct β β + 2 * lam * ∑ j, |β j|) ∧
    StrictConvexOn ℝ Set.univ f ∧
    ∃! βhat : Fin p → ℝ, ∀ β : Fin p → ℝ, f βhat ≤ f β := by
  have hR : (shrunkLD Xr s).PosDef := shrunkLD_posDef Xr s hs0 hs1
  have h1 : ∀ β : Fin p → ℝ,
      lassoObjective X y lam β =
        summaryObjective (dotProduct y y) (X.transpose * X) (X.transpose.mulVec y) lam β :=
    fun β => lassoObjective_eq_summary X y lam β
  have h3 := summaryObjective_lasso_repr (dotProduct y y) (shrunkLD Xr s) r lam hR
  have h4 : ∀ β : Fin p → ℝ,
      summaryObjective (dotProduct y y) (shrunkLD Xr s) r lam β =
        dotProduct y y + (1 - s) * dotProduct β ((Xr.transpose * Xr).mulVec β) -
          2 * dotProduct β r + s * dotProduct β β + 2 * lam * ∑ j, |β j| := by
    intro β
    simp only [summaryObjective, shrunkLD_quad]
    ring
  have h5 : StrictConvexOn ℝ Set.univ
      (summaryObjective (dotProduct y y) (shrunkLD Xr s) r lam) :=
    summaryObjective_strictConvexOn _ _ _ _ hR hlam
  have hQge : ∀ β : Fin p → ℝ,
      s * dotProduct β β ≤ dotProduct β ((shrunkLD Xr s).mulVec β) :=
    fun β => shrunkLD_quad_ge Xr s hs1 β
  have h6 := summaryObjective_existsUnique_min (dotProduct y y) (shrunkLD Xr s) r lam s
    hR hlam hs0 hQge
  exact ⟨h1, hR, h3, h4, h5, h6⟩

end WantedExt.Biology.LassosumWanted
