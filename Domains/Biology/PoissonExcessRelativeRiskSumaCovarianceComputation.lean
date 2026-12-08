/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Statistics.PCA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Statistics.CovarianceMatrix


/-!
# Efficient computation of the transformed dose covariance

This module preserves the work definitions for matrix multiplication, sample covariance,
and the two covariance-computation strategies. It proves that centering commutes with a linear
transformation, the resulting sample-covariance identity for positive output dimension and at
least two replicates, and both work comparisons as all three dimensions grow independently.

The finite-sum notation in `covarianceWork` elaborates to
$4 + p k + k + 2 p^2 k$, which remains within a constant factor of $p^2 k$ for $p, k \ge 1$.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, the efficient calculation of the correction term,
https://doi.org/10.1371/journal.pone.0174641.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonExcessRelativeRiskWanted

open Filter Matrix
open scoped BigOperators Topology

/-- Arithmetic work of dense `p × n` by `n × k` multiplication using a zero-initialized
accumulator: one multiplication and one addition per summand. -/
def productWork (p n k : ℕ) : ℕ :=
  ∑ _r : Fin p, ∑ _c : Fin k, ∑ _i : Fin n, 2

/-- The arithmetic work $2 + p(2k + 1) + p^2(2k + 1)$ of the unbiased sample covariance of $k$
samples with $p$ coordinates. -/
def covarianceWork (p k : ℕ) : ℕ :=
  2 + (∑ _r : Fin p, k + 1 + k) +
    ∑ _r : Fin p, ∑ _s : Fin p, 2 * k + 1

/-- The work `productWork p n k + covarianceWork p k` of first transforming the replicates by a
$p \times n$ matrix, then taking their covariance. -/
def efficientWork (p n k : ℕ) : ℕ :=
  productWork p n k + covarianceWork p k

/-- The work `covarianceWork n k + 3 p² n²` of taking the $n \times n$ dose covariance, then
evaluating each of the $p^2$ entries of the double contraction as a sum of $n^2$ terms, each
with two multiplications and one addition. -/
def directWork (p n k : ℕ) : ℕ :=
  covarianceWork n k +
    ∑ _r : Fin p, ∑ _s : Fin p, ∑ _i : Fin n, ∑ _j : Fin n, 3

private theorem center_mul (k n p : ℕ) (X : Matrix (Fin k) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    MathlibExt.Probability.Statistics.PCA.center (X * B) =
      MathlibExt.Probability.Statistics.PCA.center X * B := by
  ext i j
  simp only [MathlibExt.Probability.Statistics.PCA.center, Matrix.of_apply,
    MathlibExt.Probability.Statistics.PCA.colMean, Matrix.mul_apply, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_mul, div_mul_eq_mul_div]

private theorem covarianceWork_bounds (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    p ^ 2 * k ≤ covarianceWork p k ∧ covarianceWork p k ≤ 8 * (p ^ 2 * k) := by
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
  have hpk : p * k ≤ p ^ 2 * k := Nat.mul_le_mul_right k hp2
  have hpunit : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp
  have hkq : k ≤ p ^ 2 * k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k hpunit
  have hunit : 1 ≤ p ^ 2 * k := Nat.mul_le_mul hpunit hk
  simp only [covarianceWork, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  constructor <;> nlinarith

private theorem efficientWork_bounds (p n k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    p * n * k + p ^ 2 * k ≤ efficientWork p n k ∧
      efficientWork p n k ≤ 8 * (p * n * k + p ^ 2 * k) := by
  have h := covarianceWork_bounds p k hp hk
  have he : efficientWork p n k = 2 * p * n * k + covarianceWork p k := by
    simp [efficientWork, productWork]
    ring
  rw [he]
  constructor <;> nlinarith

private theorem directWork_bounds (p n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n ^ 2 * k + p ^ 2 * n ^ 2 ≤ directWork p n k ∧
      directWork p n k ≤ 8 * (n ^ 2 * k + p ^ 2 * n ^ 2) := by
  have h := covarianceWork_bounds n k hn hk
  have he : directWork p n k = covarianceWork n k + 3 * (p ^ 2 * n ^ 2) := by
    simp [directWork]
    ring
  rw [he]
  constructor <;> nlinarith

private theorem work_isTheta {α : Type*} (l : Filter α) (f g : α → ℕ)
    (h : ∀ᶠ s in l, g s ≤ f s ∧ f s ≤ 8 * g s) :
    Asymptotics.IsTheta l (fun s => (f s : ℝ)) (fun s => (g s : ℝ)) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound 8 ?_
    filter_upwards [h] with s hs
    simp only [Real.norm_natCast]
    exact_mod_cast hs.2
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [h] with s hs
    simp only [Real.norm_natCast, one_mul]
    exact_mod_cast hs.1

/-- **Efficient computation of the transformed dose covariance.** For $p \ge 1$, a $p \times n$
matrix $A$ and an $n \times k$ matrix $R$ of $k \ge 2$ dose replicates (columns are samples), the
unbiased sample covariance of the transformed replicates $A R$ is
$A \widehat{\operatorname{Cov}}(R) A^{\mathsf T}$.
Counted in unit-cost real operations over dense loops, transforming first and then taking the
covariance takes $\Theta(p n k + p^2 k)$ work, against $\Theta(n^2 k + p^2 n^2)$ for taking the dose
covariance first and contracting it directly, as all three dimensions grow.

Source: Z. Zhang et al., "Correction of confidence intervals in excess relative risk
models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017),
e0174641, Data and methods, the efficient calculation of the correction term,
https://doi.org/10.1371/journal.pone.0174641. -/
public theorem suma_covariance_computation (n : ℕ) :
    (∀ (p k : ℕ), 0 < p → 2 ≤ k →
      ∀ (A : Matrix (Fin p) (Fin n) ℝ) (R : Matrix (Fin n) (Fin k) ℝ),
        MathlibExt.Probability.Statistics.PCA.sampleCov (A * R)ᵀ =
          A * MathlibExt.Probability.Statistics.PCA.sampleCov Rᵀ * Aᵀ) ∧
    (Asymptotics.IsTheta (atTop : Filter (ℕ × ℕ × ℕ))
      (fun s => (efficientWork s.1 s.2.1 s.2.2 : ℝ))
      (fun s => ((s.1 * s.2.1 * s.2.2 + s.1 ^ 2 * s.2.2 : ℕ) : ℝ))) ∧
    (Asymptotics.IsTheta (atTop : Filter (ℕ × ℕ × ℕ))
      (fun s => (directWork s.1 s.2.1 s.2.2 : ℝ))
      (fun s => ((s.2.1 ^ 2 * s.2.2 + s.1 ^ 2 * s.2.1 ^ 2 : ℕ) : ℝ)))
    := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k _ _ A R
    rw [Matrix.transpose_mul, MathlibExt.Probability.Statistics.PCA.sampleCov,
      center_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      MathlibExt.Probability.Statistics.PCA.sampleCov]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  · apply work_isTheta
    filter_upwards [eventually_ge_atTop ((1, 1, 1) : ℕ × ℕ × ℕ)] with s hs
    exact efficientWork_bounds s.1 s.2.1 s.2.2 hs.1 hs.2.2
  · apply work_isTheta
    filter_upwards [eventually_ge_atTop ((1, 1, 1) : ℕ × ℕ × ℕ)] with s hs
    exact directWork_bounds s.1 s.2.1 s.2.2 hs.2.1 hs.2.2

end WantedExt.Biology.PoissonExcessRelativeRiskWanted
