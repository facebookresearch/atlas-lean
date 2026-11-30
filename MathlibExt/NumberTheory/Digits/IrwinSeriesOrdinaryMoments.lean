/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Series.RiemannRearrangement
public import MathlibExt.NumberTheory.Digits.IrwinSeriesMeasures
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathlibExt.NumberTheory.Digits.IrwinSeriesLeadingIntegral

/-!
# The ordinary-moment series for an Irwin prefix

For a base `b > 1`, a digit `d < b`, a positive prefix `n`, and a digit count `k` at least
that of `n`, the prefix reciprocal sum equals the ordered alternating series in the
ordinary moments. Dominated convergence handles `n = 1` without requiring absolute
convergence of the moment series.

## References

* Jean-François Burnol, *Measures for the Summation of Irwin Series*, INTEGERS 26 (2026),
  Article A11, Corollary 1 and Proposition 4 (pp. 8–9).
-/

namespace MetaMathlibExt

open scoped BigOperators
open Filter MeasureTheory Set
open MathlibExt.Analysis.Series.RiemannRearrangementWanted (OrderedHasSum orderedHasSum_iff)

/-- **Prefix sums as alternating ordinary-moment series.** Let $b > 1$, let $d < b$ be a digit, let
$n$ be a positive integer, let $k(n)$ be the number of occurrences of $d$ in the base-$b$
expansion of $n$, and let $k \ge k(n)$. Write $u_{j;m} = \int_{[0,1)} x^m \, d\mu_j(x)$ for the
ordinary moments of the Irwin measure $\mu_j$. Then there is a real number $S$ such that the
reciprocals $1/N$ of the positive integers $N$ whose base-$b$ expansion begins with that of $n$
and contains exactly $k$ occurrences of $d$ have sum $S$, and the partial sums
$\sum_{m=0}^{M} (-1)^m u_{k - k(n);m} / n^{m+1}$ converge to $S$ as $M \to \infty$. The first
sum is unconditional; for the alternating series only the convergence of the ordered partial
sums is asserted, since for $n = 1$ it can converge only conditionally (for example for
$b = 10$, $d = 0$ and $k = 0$).

Source: Jean-François Burnol,
*Measures for the Summation of Irwin Series*, INTEGERS 26 (2026), Article A11,
Corollary 1. -/
public theorem leadingReciprocal_hasSum_ordinaryMoments
    (b d : ℕ) (hb : 1 < b) (hd : d < b) (k n : ℕ)
    (hn : 0 < n) (hnk : digitCount b d n ≤ k) :
    ∃ S : ℝ,
      HasSum (leadingReciprocalTerm b d k n) S ∧
      OrderedHasSum
        (fun m : ℕ =>
          (-1 : ℝ) ^ m * ordinaryMoment b d (k - digitCount b d n) m hd /
            (n : ℝ) ^ (m + 1)) S := by
  let j := k - digitCount b d n
  let μ := (irwinMeasure b d j hd).restrict (Ico (0 : ℝ) 1)
  have : IsFiniteMeasure (irwinMeasure b d j hd) :=
    isFiniteMeasure_irwinMeasure_of_summable b d j hd (summable_stringWeight b d j hb hd)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hpref := integral_eq_leadingReciprocal_hasSum b d hb hd n j hn
  have hj : digitCount b d n + j = k := Nat.add_sub_of_le hnk
  rw [hj] at hpref
  refine ⟨∫ x, ((n : ℝ) + x)⁻¹ ∂μ, hpref, (orderedHasSum_iff _ _).2 ?_⟩
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := zero_lt_one.trans_le hnOne
  let f (m : ℕ) (x : ℝ) := ((-1 : ℝ) ^ m / (n : ℝ) ^ (m + 1)) * x ^ m
  let F (N : ℕ) (x : ℝ) := (1 - (-x / (n : ℝ)) ^ N) / ((n : ℝ) + x)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  have hratio {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) : ‖-x / (n : ℝ)‖ < 1 := by
    rw [norm_div, norm_neg, Real.norm_of_nonneg hx.1, Real.norm_of_nonneg hnR.le, div_lt_one hnR]
    exact hx.2.trans_le hnOne
  have hgeom (N : ℕ) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      (∑ m ∈ Finset.range N, f m x) = F N x := by
    have hnx : 0 < (n : ℝ) + x := add_pos_of_pos_of_nonneg hnR hx.1
    have he : 1 - (-x / (n : ℝ)) = ((n : ℝ) + x) / n := by
      rw [neg_div, sub_neg_eq_add, add_div, div_self hnR.ne']
    calc
      _ = (∑ m ∈ Finset.range N, (-x / (n : ℝ)) ^ m) / n := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [f]
        rw [show -x = (-1 : ℝ) * x by ring, div_pow, mul_pow, div_div, pow_succ]
        ring
      _ = _ := by
        change _ = (1 - (-x / (n : ℝ)) ^ N) / ((n : ℝ) + x)
        apply (eq_div_iff hnx.ne').2
        rw [div_mul_eq_mul_div, mul_div_assoc, ← he, geom_sum_mul_neg]
  have hpartial (N : ℕ) :
      (∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * ordinaryMoment b d j m hd / (n : ℝ) ^ (m + 1)) =
        ∫ x, F N x ∂μ := by
    calc
      _ = ∑ m ∈ Finset.range N, ∫ x, f m x ∂μ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [f]
        rw [integral_const_mul, ordinaryMoment_eq_integral]
        change _ = _ * (∫ x, x ^ m ∂μ)
        ring
      _ = _ := by
        rw [← integral_finsetSum]
        · exact integral_congr_ae (hmem.mono fun x hx ↦ hgeom N x hx)
        · intro m _
          have hpow : Integrable (fun x : ℝ ↦ x ^ m) μ :=
            (continuous_id.pow m).continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
          exact hpow.const_mul _
  change Tendsto (fun N ↦ ∑ m ∈ Finset.range N,
    (-1 : ℝ) ^ m * ordinaryMoment b d j m hd / (n : ℝ) ^ (m + 1)) atTop _
  simp only [hpartial]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 / (n : ℝ)) ?_
    (integrable_const _) ?_ ?_
  · intro N
    exact (show Measurable (F N) by dsimp [F]; fun_prop).aestronglyMeasurable
  · intro N
    filter_upwards [hmem] with x hx
    have hnx : 0 < (n : ℝ) + x := add_pos_of_pos_of_nonneg hnR hx.1
    have hpow : ‖(-x / (n : ℝ)) ^ N‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hratio hx).le
    have hnum : ‖1 - (-x / (n : ℝ)) ^ N‖ ≤ 2 := calc
      _ ≤ ‖(1 : ℝ)‖ + ‖(-x / (n : ℝ)) ^ N‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, show (2 : ℝ) = 1 + 1 by norm_num]
        exact add_le_add_right hpow 1
    change ‖(1 - (-x / (n : ℝ)) ^ N) / ((n : ℝ) + x)‖ ≤ 2 / (n : ℝ)
    rw [norm_div, Real.norm_of_nonneg hnx.le]
    exact (div_le_div_of_nonneg_right hnum hnx.le).trans
      (div_le_div_of_nonneg_left (by norm_num) hnR (le_add_of_nonneg_right hx.1))
  · filter_upwards [hmem] with x hx
    have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa only [F, sub_zero, one_div] using
      (hone.sub (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hratio hx))).div_const ((n : ℝ) + x)

end MetaMathlibExt
