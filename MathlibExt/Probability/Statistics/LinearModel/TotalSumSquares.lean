/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.LinearModel.FittedProjection

/-!
# Centered sums of squares for least squares

When the column space contains the constant vector, the fitted vector minus the response
mean is orthogonal to the residual. The centered total sum of squares therefore splits into
explained and residual sums of squares, even when the design has deficient rank.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.LinearModel

open MathlibExt.Probability.FiniteProbability WithLp

/-- **Decomposition of the total sum of squares.** For a finite real design whose column
space contains the constant-one vector, let `f` be the orthogonal projection of the response
`y` onto that space and let `ȳ` be its sample mean. The centered sum `∑ i, (y i - ȳ) ^ 2`
is the sum of `∑ i, (f i - ȳ) ^ 2` and `∑ i, (y i - f i) ^ 2`. No rank hypothesis is needed;
`least_squares_fitted_projection` identifies `f` as the fitted vector of every minimizer.
For an empty sample all three sums are zero.
See Rodríguez, *Generalized Linear Models*, §§2.3.3 and 2.4.4, for the classical sums of squares
and coefficient of determination. -/
theorem least_squares_total_sum_squares {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (hOne : toLp 2 (fun _ : m => (1 : ℝ)) ∈ X.toEuclideanLin.range) :
    let f := X.toEuclideanLin.range.starProjection y
    let μ := sampleMean (fun i => y i)
    (∑ i, (y i - μ) ^ 2) = (∑ i, (f i - μ) ^ 2) + ∑ i, (y i - f i) ^ 2 := by
  intro f μ
  let K := X.toEuclideanLin.range
  let c : EuclideanSpace ℝ m := toLp 2 (fun _ => μ)
  have hc : c ∈ K := by
    have heq : c = μ • toLp 2 (fun _ : m => (1 : ℝ)) := by
      ext i
      simp [c]
    rw [heq]
    exact K.smul_mem μ hOne
  have hf : f - c ∈ K := K.sub_mem (K.starProjection_apply_mem y) hc
  have ho : inner ℝ (y - f) (f - c) = 0 := K.starProjection_inner_eq_zero y _ hf
  have hadd : (y - f) + (f - c) = y - c := sub_add_sub_cancel _ _ _
  have hsq : ‖y - c‖ ^ 2 = ‖y - f‖ ^ 2 + ‖f - c‖ ^ 2 := by
    simpa only [hadd, sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real ho
  simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, c, PiLp.toLp_apply] using
    hsq.trans (add_comm _ _)

/-- **The least-squares coefficient of determination lies in the unit interval.** When the
finite real design contains the constant-one vector in its column space and the response is
not constant, the centered total sum of squares is positive and `1 - RSS / TSS` lies in `[0, 1]`,
where `RSS` is the squared residual from the orthogonal projection and `TSS` the squared
variation about the sample mean. See Rodríguez, *Generalized Linear Models*, §2.4.4. -/
theorem least_squares_rSquared_mem_Icc {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (hOne : toLp 2 (fun _ : m => (1 : ℝ)) ∈ X.toEuclideanLin.range)
    (hy : ¬ ∃ c : ℝ, ∀ i, y i = c) :
    let f := X.toEuclideanLin.range.starProjection y
    let μ := sampleMean (fun i => y i)
    let tss := ∑ i, (y i - μ) ^ 2
    let rss := ∑ i, (y i - f i) ^ 2
    0 < tss ∧ 1 - rss / tss ∈ Set.Icc (0 : ℝ) 1 := by
  intro f μ tss rss
  let c : EuclideanSpace ℝ m := toLp 2 (fun _ => μ)
  have hc : y - c ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    exact hy ⟨μ, fun i => congrArg (fun w : EuclideanSpace ℝ m => w i) h'⟩
  have hpos : 0 < tss := by
    simpa only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, c, PiLp.toLp_apply, tss] using
      pow_pos (norm_pos_iff.mpr hc) 2
  have heq : tss = (∑ i, (f i - μ) ^ 2) + rss := least_squares_total_sum_squares X y hOne
  have hle : rss ≤ tss := by
    rw [heq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrss : 0 ≤ rss := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨hpos, sub_nonneg.mpr ((div_le_one hpos).mpr hle),
    sub_le_self _ (div_nonneg hrss hpos.le)⟩

end MathlibExt.Probability.Statistics.LinearModel
