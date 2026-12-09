/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsCoeffTendstoGaussianCdfOfNegRealRoots

/-!
# Tests of Gaussian limits for polynomial coefficients

The binomial family has strictly negative roots and divergent variance. Multiplication by `X`
adds a zero root, and a negative nonzero scalar leaves the normalized distribution unchanged.
An initial zero polynomial tests the eventual nonzero evaluation required by variance divergence.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Theorem 5 (`integers-2024-A54-thm-5`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative

namespace FixedPointsKPermutationsCoeffTendstoGaussianCdfOfNegRealRoots

open Filter Polynomial Topology ProbabilityTheory

private noncomputable def q (a : ℝ) (shift : Bool) (n : ℕ) : ℝ[X] :=
  C a * (if shift then X else 1) * (X + C 1) ^ (n + 2)

private theorem q_splits (a : ℝ) (shift : Bool) (n : ℕ) : (q a shift n).Splits := by
  apply Splits.mul
  · apply Splits.mul (Splits.C a)
    cases shift <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Splits.one
    · exact Splits.X
  · exact (Splits.X_add_C 1).pow _

private theorem q_roots_nonpos (a : ℝ) (ha : a ≠ 0) (shift : Bool) (n : ℕ)
    (r : ℝ) (hr : r ∈ (q a shift n).roots) : r ≤ 0 := by
  have h := Polynomial.isRoot_of_mem_roots hr
  cases shift
  · simp [q, Polynomial.IsRoot.def, ha] at h
    linarith
  · simp [q, Polynomial.IsRoot.def, ha] at h
    rcases h with h | h <;> linarith

private theorem q_mean (a : ℝ) (ha : a ≠ 0) (shift : Bool) (n : ℕ) :
    (q a shift n).derivative.eval 1 / (q a shift n).eval 1 =
      (n + 2 : ℝ) / 2 + (if shift then 1 else 0) := by
  cases shift <;>
    simp [q, derivative_mul, derivative_pow_succ] <;>
    simp only [pow_succ] <;>
    field_simp <;> ring

private theorem q_variance (a : ℝ) (ha : a ≠ 0) (shift : Bool) (n : ℕ) :
    (q a shift n).derivative.eval 1 / (q a shift n).eval 1 +
      (q a shift n).derivative.derivative.eval 1 / (q a shift n).eval 1 -
      ((q a shift n).derivative.eval 1 / (q a shift n).eval 1) ^ 2 =
      (n + 2 : ℝ) / 4 := by
  cases shift <;>
    simp [q, derivative_mul, derivative_pow_succ] <;>
    simp only [pow_succ] <;>
    field_simp <;> ring

private theorem variance_tendsto :
    Tendsto (fun n : ℕ => (n + 2 : ℝ) / 4) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  exact h.atTop_div_const (by norm_num)

private theorem binomial_cdf (a : ℝ) (ha : a ≠ 0) (shift : Bool) (x : ℝ) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range ((q a shift n).natDegree + 1) with
        (((j : ℕ) : ℝ) - ((n + 2 : ℝ) / 2 + (if shift then 1 else 0))) /
          Real.sqrt ((n + 2 : ℝ) / 4) ≤ x, (q a shift n).coeff j) / (q a shift n).eval 1)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have h := MetaMathlibExt.coeff_tendsto_gaussian_cdf_of_neg_real_roots (q a shift)
    (q_splits a shift) (q_roots_nonpos a ha shift)
  dsimp only at h
  have hv : Tendsto (fun n : ℕ =>
      (q a shift n).derivative.eval 1 / (q a shift n).eval 1 +
        (q a shift n).derivative.derivative.eval 1 / (q a shift n).eval 1 -
        ((q a shift n).derivative.eval 1 / (q a shift n).eval 1) ^ 2) atTop atTop := by
    simpa only [q_variance a ha shift] using variance_tendsto
  have hcdf := h hv x
  simp only [q_variance a ha shift] at hcdf
  simpa only [q_mean a ha shift] using hcdf

example (x : ℝ) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range ((q 1 false n).natDegree + 1) with
        (((j : ℕ) : ℝ) - (n + 2 : ℝ) / 2) / Real.sqrt ((n + 2 : ℝ) / 4) ≤ x,
        (q 1 false n).coeff j) / (q 1 false n).eval 1)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using
    binomial_cdf 1 one_ne_zero false x

example (x : ℝ) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range ((q (-3) true n).natDegree + 1) with
        (((j : ℕ) : ℝ) - ((n + 2 : ℝ) / 2 + 1)) / Real.sqrt ((n + 2 : ℝ) / 4) ≤ x,
        (q (-3) true n).coeff j) / (q (-3) true n).eval 1)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  simpa only [↓reduceIte] using binomial_cdf (-3) (by norm_num) true x

private noncomputable def initiallyZeroQ (n : ℕ) : ℝ[X] :=
  if n = 0 then 0 else q 1 false n

example (x : ℝ) :
    let μ : ℕ → ℝ := fun n =>
      (initiallyZeroQ n).derivative.eval 1 / (initiallyZeroQ n).eval 1
    let σ2 : ℕ → ℝ := fun n =>
      (initiallyZeroQ n).derivative.eval 1 / (initiallyZeroQ n).eval 1 +
        (initiallyZeroQ n).derivative.derivative.eval 1 / (initiallyZeroQ n).eval 1 - μ n ^ 2
    Tendsto (fun n => (∑ j ∈ Finset.range ((initiallyZeroQ n).natDegree + 1) with
        (((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n) ≤ x,
        (initiallyZeroQ n).coeff j) / (initiallyZeroQ n).eval 1)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  classical
  have hsplit : ∀ n, (initiallyZeroQ n).Splits := by
    intro n
    dsimp [initiallyZeroQ]
    split_ifs
    · exact Splits.zero
    · exact q_splits 1 false n
  have hroot : ∀ n, ∀ r ∈ (initiallyZeroQ n).roots, r ≤ 0 := by
    intro n r hr
    by_cases hn : n = 0
    · simp [initiallyZeroQ, hn] at hr
    · exact q_roots_nonpos 1 one_ne_zero false n r (by simpa [initiallyZeroQ, hn] using hr)
  have hv : Tendsto (fun n =>
      (initiallyZeroQ n).derivative.eval 1 / (initiallyZeroQ n).eval 1 +
        (initiallyZeroQ n).derivative.derivative.eval 1 / (initiallyZeroQ n).eval 1 -
        ((initiallyZeroQ n).derivative.eval 1 / (initiallyZeroQ n).eval 1) ^ 2) atTop atTop := by
    apply variance_tendsto.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [initiallyZeroQ, ite_eq_right hn.ne']
    exact (q_variance 1 one_ne_zero false n).symm
  exact MetaMathlibExt.coeff_tendsto_gaussian_cdf_of_neg_real_roots
    initiallyZeroQ hsplit hroot hv x

end FixedPointsKPermutationsCoeffTendstoGaussianCdfOfNegRealRoots

end MathlibExtTest.Combinatorics.Enumerative
