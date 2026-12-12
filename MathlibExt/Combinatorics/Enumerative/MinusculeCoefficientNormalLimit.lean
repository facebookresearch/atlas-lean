/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MinusculePolynomial
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import all MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm
import all MathlibExt.Combinatorics.Enumerative.MinusculePolynomialLogConcavity
import MathlibExt.Probability.CharFunStandardizedBinomial
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Gaussian limit for the coefficients of the type-A minuscule polynomials

The coefficient identity in the binomial closed form is a difference of an even and an odd
binomial row. Pascal's rule folds each row into a fair binomial law with one fewer trial.
The odd row is a vanishing correction; the even row rounds a binomial count up after halving
it. This bounded rounding does not affect its normal limit.
-/

namespace MetaMathlibExt
namespace MinusculeNormal

open Finset Polynomial Filter Topology MeasureTheory ProbabilityTheory
open MathlibExt.Probability.CharFunStandardizedBinomial
open scoped unitInterval

private noncomputable def bin (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (m + 1), f j * (m.choose j : ℝ)) / 2 ^ m

private lemma bin_one (m : ℕ) : bin m (fun _ => 1) = 1 := by
  simp only [bin, one_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

private lemma bin_mono (m : ℕ) {f g : ℕ → ℝ} (h : ∀ j, f j ≤ g j) : bin m f ≤ bin m g := by
  unfold bin; gcongr with j; exact h j

private lemma bin_nonneg (m : ℕ) {f : ℕ → ℝ} (h : ∀ j, 0 ≤ f j) : 0 ≤ bin m f := by
  unfold bin; exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (h j) (Nat.cast_nonneg _))
    (by positivity)

private lemma pairs (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (2 * m), f j = ∑ k ∈ range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

private lemma odd_row (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), f k * ((2 * n + 2).choose (2 * k + 1) : ℝ) =
      bin (2 * n + 1) (fun j => f (j / 2)) * 2 ^ (2 * n + 1) := by
  rw [bin, div_mul_cancel₀ _ (by positivity), show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pairs]
  apply sum_congr rfl; intro k _
  rw [Nat.mul_succ, Nat.choose_succ_succ (2 * n + 1) (2 * k), Nat.cast_add,
    show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega]; ring

private lemma even_row (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (m + 2), f k * ((2 * m + 2).choose (2 * k) : ℝ) =
      bin (2 * m + 1) (fun j => f ((j + 1) / 2)) * 2 ^ (2 * m + 1) := by
  let N := 2 * m + 1
  rw [bin, div_mul_cancel₀ _ (by positivity), show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pairs]
  have ev (k : ℕ) : (2 * k + 1) / 2 = k := by omega
  have od (k : ℕ) : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [ev, od, sum_add_distrib]
  rw [Nat.mul_succ, sum_range_succ' (fun k => f k * ((2 * m + 2).choose (2 * k) : ℝ)) (m + 1)]
  have split (k : ℕ) : f (k + 1) * ((2 * m + 2).choose (2 * (k + 1)) : ℝ) =
      f (k + 1) * (N.choose (2 * k + 1) : ℝ) + f (k + 1) * (N.choose (2 * (k + 1)) : ℝ) := by
    dsimp only [N]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.choose_succ_succ (2 * m + 1) (2 * k + 1), Nat.cast_add, mul_add]
  simp only [split, sum_add_distrib]
  have shift : (∑ k ∈ range (m + 1), f (k + 1) * (N.choose (2 * (k + 1)) : ℝ)) + f 0 =
      ∑ k ∈ range (m + 1), f k * (N.choose (2 * k) : ℝ) := by
    have h := sum_range_succ' (fun k => f k * (N.choose (2 * k) : ℝ)) (m + 1)
    rw [sum_range_succ] at h
    simpa [N, Nat.choose_eq_zero_of_lt (by omega : 2 * m + 1 < 2 * (m + 1))] using h.symm
  simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  dsimp only [N] at *; linarith

private noncomputable abbrev coeff (n k : ℕ) : ℝ := ((minusculePolynomialA n).coeff k : ℚ)

private lemma row_identity (n k : ℕ) (hk : k ≤ n) :
    16 * coeff n k = 4 * ((n : ℝ) + 1) * ((2 * n).choose (2 * k) : ℕ) -
      2 * ((2 * n + 2).choose (2 * k + 1) : ℕ) := by
  have h := minusculePolynomialA_comp_sq.binomial_coeff n k hk
  have c : (minusculePolynomialA n).coeff k =
      (k : ℚ) * (n - k) * (2 * n + 2).choose (2 * k + 1) / (4 * n + 2) := by
    rw [coeff_minusculePolynomialA]; split_ifs with e
    · rfl
    · simp only [mem_Icc, not_and_or, not_le] at e
      rcases (by omega : k = 0 ∨ k = n) with rfl | rfl <;> simp
  change 16 * (((minusculePolynomialA n).coeff k : ℚ) : ℝ) = _
  rw [c]; exact_mod_cast h

-- Scaling both the partial and full row by the same positive factor avoids a separate
-- evaluation of the row sum. The coefficient of the correction is 2 / (n + 1).
private noncomputable def scaled (m : ℕ) (f : ℕ → ℝ) :=
  (∑ k ∈ range (m + 2), f k * coeff (m + 1) k) * 16 /
    (4 * ((m : ℝ) + 2) * 2 ^ (2 * m + 1))

private lemma scaled_eq (m : ℕ) (f : ℕ → ℝ) : scaled m f =
    bin (2 * m + 1) (fun j => f ((j + 1) / 2)) -
    2 / ((m : ℝ) + 2) * bin (2 * (m + 1) + 1) (fun j => f (j / 2)) := by
  have idn : ∀ k ∈ range (m + 2), 16 * coeff (m + 1) k = _ := fun k hk =>
    row_identity (m + 1) k (by simpa only [mem_range, Nat.lt_succ_iff] using hk)
  have h := sum_congr (s₁ := range (m + 2)) rfl (fun k hk => congrArg (f k * ·) (idn k hk))
  simp only [mul_sub, sum_sub_distrib] at h
  have fold (k : ℕ) : f k * (4 * ((m + 1 : ℕ) + 1 : ℝ) * ((2 * (m + 1)).choose (2 * k) : ℕ)) =
      4 * ((m : ℝ) + 2) * (f k * ((2 * m + 2).choose (2 * k) : ℝ)) := by
    rw [Nat.mul_succ]; push_cast; ring
  have left (k : ℕ) : f k * (16 * coeff (m + 1) k) = 16 * (f k * coeff (m + 1) k) := by ring
  have right (k : ℕ) : f k * (2 * (((2 * (m + 1) + 2).choose (2 * k + 1) : ℕ) : ℝ)) =
      2 * (f k * ((2 * (m + 1) + 2).choose (2 * k + 1) : ℕ)) := by ring
  simp only [fold, left, right, ← mul_sum] at h
  rw [even_row, odd_row] at h
  unfold scaled; field_simp; rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add] at h
  linear_combination h

private noncomputable abbrev half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable abbrev Phi := cdf (gaussianReal 0 1)
private noncomputable def cutoff (m : ℕ) (x : ℝ) := (m : ℝ) / 2 + x * √((m : ℝ) / 4)
private noncomputable def probLE (m : ℕ) (t : ℝ) := bin m (fun j => if (j : ℝ) ≤ t then 1 else 0)

private lemma bin_cdf (m : ℕ) (hm : 0 < m) (x : ℝ) :
    cdf (standardizedBinomial m half) x = probLE m (cutoff m x) := by
  rw [cdf_eq_real, standardizedBinomial, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have scale : (m : ℝ) * (half : ℝ) * (1 - (half : ℝ)) = m / 4 := by dsimp [half]; ring
  have E : (fun z : ℝ => (z - m * (half : ℝ)) / √(m * (half : ℝ) * (1 - (half : ℝ)))) ⁻¹'
      Set.Iic x = Set.Iic (cutoff m x) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic, scale,
      div_le_iff₀ (by positivity : 0 < √((m : ℝ) / 4))]
    dsimp [half, cutoff]; constructor <;> intro h <;> linarith
  rw [E, ← integral_indicator_one measurableSet_Iic, integral_map_cast_binomial,
    ← Nat.range_succ_eq_Iic,
    probLE, bin, sum_div]
  apply sum_congr rfl; intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Set.indicator_apply, Set.mem_Iic, Pi.one_apply, smul_eq_mul]
  have weight : (half : ℝ) ^ j * (1 - (half : ℝ)) ^ (m - j) = (2 ^ m : ℝ)⁻¹ := by
    change (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (m - j) = _
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle,
      one_div, inv_pow]
  rw [mul_assoc ((m.choose j : ℕ) : ℝ) _ _, weight]; split_ifs <;> ring

private lemma normal_limit (x : ℝ) :
    Tendsto (fun m => probLE m (cutoff m x)) atTop (𝓝 (Phi x)) := by
  let μ (n : ℕ) : ProbabilityMeasure ℝ := ⟨standardizedBinomial n half, inferInstance⟩
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have weak : Tendsto μ atTop (𝓝 γ) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun; intro t
    simpa [μ, γ, charFun_gaussianReal] using
      tendsto_charFun_standardizedBinomial half (by norm_num [half]) (by norm_num [half]) t
  have := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal)) one_ne_zero
  have port := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak
    (E := Set.Iic x) (by simp [γ])
  have cdfLim : Tendsto (fun n => cdf (standardizedBinomial n half) x) atTop (𝓝 (Phi x)) := by
    simpa only [Function.comp_def, μ, γ, ProbabilityMeasure.coe_mk, Phi, cdf_eq_real,
      measureReal_def] using
      (ENNReal.tendsto_toReal (measure_ne_top (γ : Measure ℝ) _)).comp port
  exact cdfLim.congr' ((eventually_gt_atTop 0).mono fun m hm => bin_cdf m hm x)

private lemma probLE_mono (m : ℕ) : Monotone (probLE m) := by
  intro a b hab; apply bin_mono; intro j; split_ifs <;> norm_num; linarith

private lemma moving_cutoff {t : ℕ → ℝ} {x : ℝ} (ht : Tendsto t atTop (𝓝 x)) :
    Tendsto (fun m => probLE (2 * m + 1) (cutoff (2 * m + 1) (t m))) atTop (𝓝 (Phi x)) := by
  have grow : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun m hm => by omega
  have mono (m) : Monotone (fun y => probLE m (cutoff m y)) :=
    (probLE_mono m).comp (fun _ _ h =>
      add_le_add_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) _)
  have cont := (continuous_cdf_gaussianReal 0 one_ne_zero).continuousAt (x := x)
  apply tendsto_order.mpr; constructor
  · intro a ha
    obtain ⟨y, hy, hay⟩ := (cont.tendsto.eventually_const_lt ha).exists_lt
    filter_upwards [((normal_limit y).comp grow).eventually_const_lt hay, ht.eventually_const_lt hy]
      with m h1 h2 using h1.trans_le (mono _ h2.le)
  · intro b hb
    obtain ⟨y, hy, hyb⟩ := (cont.tendsto.eventually_lt_const hb).exists_gt
    filter_upwards [((normal_limit y).comp grow).eventually_lt_const hyb, ht.eventually_lt_const hy]
      with m h1 h2 using (mono _ h2.le).trans_lt h1

private noncomputable def sigma (n : ℕ) := √(((n : ℝ) ^ 2 - n - 2) / (8 * ((n : ℝ) - 1)))
private noncomputable def threshold (m : ℕ) (x : ℝ) := ((m : ℝ) + 1) / 2 + x * sigma (m + 1)
private noncomputable def event (m : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  if (k : ℝ) ≤ threshold m x then 1 else 0

private noncomputable def width (m : ℕ) := √(((2 : ℝ) * m + 1) / 4)
private lemma width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

private lemma correction_tendsto : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)

private lemma width_inv : Tendsto (fun m : ℕ => (width m)⁻¹) atTop (𝓝 0) := by
  apply Filter.Tendsto.inv_tendsto_atTop
  apply Real.tendsto_sqrt_atTop.comp
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  exact (tendsto_atTop_add_const_right atTop 1 grow).atTop_div_const (by norm_num : (0 : ℝ) < 4)

private lemma ratio_limit : Tendsto (fun m : ℕ => 2 * sigma (m + 1) / width m) atTop (𝓝 1) := by
  have inv := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have lim : Tendsto (fun m : ℕ => (2 + 2 * (m : ℝ)⁻¹ - 4 * ((m : ℝ)⁻¹) ^ 2) /
      (2 + (m : ℝ)⁻¹)) atTop (𝓝 ((2 + 2 * 0 - 4 * 0 ^ 2) / (2 + 0) : ℝ)) :=
    (((tendsto_const_nhds.add (inv.const_mul 2)).sub ((inv.pow 2).const_mul 4))).div
      (tendsto_const_nhds.add inv) (by norm_num)
  have lim' := lim.sqrt
  norm_num at lim'
  refine lim'.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (m : ℝ) ≠ 0 := by linarith
  have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 - (m + 1) - 2 := by nlinarith
  unfold sigma width; push_cast
  have pos : 0 ≤ ((m + 1 : ℝ) ^ 2 - (m + 1) - 2) / (8 * ((m : ℝ) + 1 - 1)) :=
    div_nonneg hpos (by linarith)
  have four : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have twice (z : ℝ) : 2 * √z = √(4 * z) := by rw [Real.sqrt_mul (by norm_num), four]
  rw [twice, ← Real.sqrt_div (mul_nonneg (by norm_num) pos)]
  congr 1; field_simp [hn]; ring

private lemma rounded_limit (x : ℝ) : Tendsto (fun m => bin (2 * m + 1)
    (fun j => event m x ((j + 1) / 2))) atTop (𝓝 (Phi x)) := by
  let t (m : ℕ) (a : ℝ) := (1 / 2 - a) * (width m)⁻¹ + x * (2 * sigma (m + 1) / width m)
  have lim (a : ℝ) : Tendsto (fun m => t m a) atTop (𝓝 x) := by
    simpa [t] using (width_inv.const_mul (1 / 2 - a)).add (ratio_limit.const_mul x)
  have cut (m : ℕ) (a : ℝ) : cutoff (2 * m + 1) (t m a) = 2 * threshold m x - a := by
    simp only [cutoff, t, threshold, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    change _ + _ * width m = _; field_simp [ne_of_gt (width_pos m)]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (moving_cutoff (lim 1)) (moving_cutoff (lim 0))
  · intro m; unfold probLE; apply bin_mono; intro j
    rw [cut]; unfold event; split_ifs <;> norm_num
    have hj : 2 * ((j + 1) / 2) ≤ j + 1 := by omega
    have hr : (2 : ℝ) * ((↑((j + 1) / 2 : ℕ)) : ℝ) ≤ j + 1 := by exact_mod_cast hj
    linarith
  · intro m; unfold probLE; apply bin_mono; intro j
    rw [cut]; unfold event; split_ifs <;> norm_num
    have hj : j ≤ 2 * ((j + 1) / 2) := by omega
    have hr : (j : ℝ) ≤ 2 * ((↑((j + 1) / 2 : ℕ)) : ℝ) := by exact_mod_cast hj
    linarith

private lemma scaled_limit (x : ℝ) : Tendsto (fun m => scaled m (event m x)) atTop (𝓝 (Phi x)) := by
  have bd (m j : ℕ) : 0 ≤ event m x j ∧ event m x j ≤ 1 := by unfold event; split_ifs <;> norm_num
  have err : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 2) * bin (2 * (m + 1) + 1)
      (fun j => event m x (j / 2))) atTop (𝓝 0) := by
    apply squeeze_zero (fun m => mul_nonneg (by positivity) (bin_nonneg _ (fun j => (bd m _).1)))
      _ correction_tendsto
    intro m; conv_rhs => rw [← mul_one (2 / ((m : ℝ) + 2))]
    exact mul_le_mul_of_nonneg_left ((bin_mono _ fun j => (bd m _).2).trans_eq (bin_one _))
      (by positivity)
  simpa only [scaled_eq, sub_zero] using (rounded_limit x).sub err

private lemma total_limit : Tendsto (fun m => scaled m (fun _ => 1)) atTop (𝓝 1) := by
  simp only [scaled_eq, bin_one, mul_one]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub correction_tendsto

private lemma eval_total (n : ℕ) (hn : 0 < n) :
    (((minusculePolynomialA n).eval 1 : ℚ) : ℝ) = ∑ k ∈ range n, coeff n k := by
  have hd : (minusculePolynomialA n).natDegree < n := by
    apply lt_of_le_of_lt (b := n - 1) (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by omega)
    intro k hk; rw [coeff_minusculePolynomialA, ite_eq_right (by simp only [mem_Icc]; omega)]
  rw [eval_eq_sum_range' hd]; push_cast; simp [coeff]

end MinusculeNormal

open Polynomial Filter Topology ProbabilityTheory Finset MinusculeNormal in
/-- **Asymptotic normality of the coefficients of the minuscule polynomials.** Let $N_{n,k}$ be
the coefficient of $x^k$ in the type-A minuscule polynomial $N_n(x)$, and let
$\sigma_n = \sqrt{(n^2 - n - 2)/(8(n - 1))}$. Then for every real $x$, the sum of the
coefficients $N_{n,k}$ over $0 \le k < n$ with $k \le n/2 + x \sigma_n$, divided by $N_n(1)$,
tends to $\Phi(x)$ as $n \to \infty$, where $\Phi$ is the distribution function of the standard
normal distribution.

The centring $n/2$ and the scale $\sigma_n^2$ are the mean and the variance of the coefficient
distribution $k \mapsto N_{n,k}/N_n(1)$.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Theorem 13. -/
public theorem minusculePolynomialA_asymptotically_normal (x : ℝ) :
    Tendsto (fun n : ℕ =>
        (∑ k ∈ (Finset.range n).filter (fun k : ℕ =>
            (k : ℝ) ≤ n / 2 + x * √(((n : ℝ) ^ 2 - n - 2) / (8 * ((n : ℝ) - 1)))),
          ((minusculePolynomialA n).coeff k : ℝ)) / (((minusculePolynomialA n).eval 1 : ℚ) : ℝ))
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have lim := (scaled_limit x).div total_limit (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at lim
  refine lim.congr fun m => ?_
  have z : coeff (m + 1) (m + 1) = 0 := by simp [coeff, coeff_minusculePolynomialA]
  change scaled m (event m x) / scaled m (fun _ => 1) = _
  rw [eval_total _ (by omega)]
  unfold scaled
  rw [div_div_div_cancel_right₀ (by positivity), mul_div_mul_right _ _ (by norm_num : (16 : ℝ) ≠ 0)]
  simp only [sum_range_succ _ (m + 1), z, mul_zero, add_zero, one_mul, sum_filter]
  congr 1; apply sum_congr rfl; intro k _
  unfold event threshold sigma; push_cast; split_ifs <;> simp_all [coeff]

end MetaMathlibExt
