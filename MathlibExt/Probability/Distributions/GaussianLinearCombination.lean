/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Linear combinations of independent real Gaussians

If the real random variables `X i`, indexed by a finite type, are independent under a measure
`P` (which makes `P` a probability measure) and `X i` has law `gaussianReal (μ i) (v i)`, then for
real coefficients `a i` the linear combination `∑ i, a i * X i` has law
`gaussianReal (∑ i, a i * μ i) (∑ i, a i ^ 2 * v i)`.

Mathlib shows that such a sum is Gaussian (`iIndepFun.hasGaussianLaw_fun_sum`), and a Gaussian
law on `ℝ` is determined by its mean and variance (`HasGaussianLaw.map_eq_gaussianReal`). The
mean is computed by linearity of the integral and the variance by `IndepFun.variance_sum`.

## Main results

* `ProbabilityTheory.iIndepFun.hasLaw_sum_mul_gaussianReal`: the law of the linear combination.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
  {X : ι → Ω → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}

/-- **Linear combinations of independent Gaussians.** Let $P$ be a measure on a measurable
space $\Omega$, let $\iota$ be a finite set, and let $X_i$ ($i \in \iota$) be real random
variables on $\Omega$ that are independent under $P$ (independence includes $P(\Omega) = 1$),
with $X_i$ normal under $P$ with mean $\mu_i$ and variance $v_i \ge 0$; a normal law of variance
$0$ is the point mass at its mean. For real numbers $a_i$, the random variable
$\sum_{i \in \iota} a_i X_i$ is normal under $P$ with mean $\sum_{i \in \iota} a_i \mu_i$ and
variance $\sum_{i \in \iota} a_i^2 v_i$.

Source: derived here. -/
theorem iIndepFun.hasLaw_sum_mul_gaussianReal (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (a : ι → ℝ) :
    HasLaw (fun ω => ∑ i, a i * X i ω)
      (gaussianReal (∑ i, a i * μ i) (∑ i, ⟨a i ^ 2, sq_nonneg _⟩ * v i)) P := by
  set Y : ι → Ω → ℝ := fun i ω => a i * X i ω with hYdef
  have hY (i : ι) :
      HasLaw (Y i) (gaussianReal (a i * μ i) (⟨a i ^ 2, sq_nonneg _⟩ * v i)) P :=
    gaussianReal_const_mul (hX i) (a i)
  have hindY : iIndepFun Y P :=
    hind.comp (fun i t => a i * t) fun i => measurable_const_mul (a i)
  have hG : HasGaussianLaw (fun ω => ∑ i, Y i ω) P :=
    hindY.hasGaussianLaw_fun_sum fun i => (hY i).hasGaussianLaw
  have hmean : ∫ ω, ∑ i, Y i ω ∂P = ∑ i, a i * μ i := by
    rw [integral_finsetSum _ fun i _ => (hY i).hasGaussianLaw.integrable]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hY i).integral_eq, integral_id_gaussianReal]
  have hvar : variance (fun ω => ∑ i, Y i ω) P = ∑ i, a i ^ 2 * (v i : ℝ) := by
    rw [show (fun ω => ∑ i, Y i ω) = ∑ i, Y i by ext ω; simp,
      IndepFun.variance_sum (fun i _ => (hY i).hasGaussianLaw.memLp_two)
        fun i _ j _ hij => hindY.indepFun hij]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hY i).variance_eq, variance_id_gaussianReal]
    rfl
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmean, hvar]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => by positivity), NNReal.coe_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

end ProbabilityTheory
