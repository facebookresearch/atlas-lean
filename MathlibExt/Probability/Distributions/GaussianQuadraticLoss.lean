/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Ring

/-! # Quadratic loss under a multivariate Gaussian law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma expanded_loss (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ W *ᵥ x = ∑ i, ∑ j, W i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma coord_memLp {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (multivariateGaussian μ S) :=
  IsGaussian.memLp_two_id.comp_measurePreserving (measurePreserving_eval_multivariateGaussian hS)

private lemma centered_coord_memLp {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (a : ι → ℝ) (i : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x i - a i) 2 (multivariateGaussian μ S) :=
  (coord_memLp hS i).sub (memLp_const _)

/-- For a finite coordinate set, Gaussian mean `μ`, positive semidefinite covariance `S`, any
real weight matrix `W` and center `a`, the quadratic loss `(x-a)ᵀ W (x-a)` is integrable.
Sources: Derived here from finite Gaussian second moments. -/
theorem integrable_quadraticLoss_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (W : Matrix ι ι ℝ) (a : ι → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (ofLp x - a) ⬝ᵥ W *ᵥ (ofLp x - a))
      (multivariateGaussian μ S) := by
  simp_rw [expanded_loss]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((centered_coord_memLp hS a i).integrable_mul (centered_coord_memLp hS a j)).const_mul _

/-- For a Gaussian on finitely many real coordinates, with mean `μ` and positive semidefinite
covariance `S`, the expected loss around any `a` under any real weight matrix `W` is
`trace (W S) + (μ-a)ᵀ W (μ-a)`.
Sources: Derived here by integrating coordinate products using the Gaussian covariance. -/
theorem integral_quadraticLoss_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (W : Matrix ι ι ℝ) (a : ι → ℝ) :
    (∫ x : EuclideanSpace ℝ ι, (ofLp x - a) ⬝ᵥ W *ᵥ (ofLp x - a)
        ∂multivariateGaussian μ S) = (W * S).trace + (ofLp μ - a) ⬝ᵥ W *ᵥ (ofLp μ - a) := by
  let P := multivariateGaussian μ S
  have hmean (i : ι) : (∫ x : EuclideanSpace ℝ ι, x i ∂P) = μ i := by
    have hp := measurePreserving_eval_multivariateGaussian (μ := μ) hS (i := i)
    calc
      _ = ∫ y : ℝ, y ∂(P.map (fun x ↦ x i)) :=
        (integral_map (f := fun y : ℝ ↦ y) hp.measurable.aemeasurable (by fun_prop)).symm
      _ = _ := by rw [show P.map (fun x ↦ x i) = _ from hp.map_eq, integral_id_gaussianReal]
  have hterm (i j : ι) : (∫ x : EuclideanSpace ℝ ι, (x i - a i) * (x j - a j) ∂P) =
      S j i + (μ i - a i) * (μ j - a j) := by
    have hc := covariance_eq_sub (centered_coord_memLp (μ := μ) hS a i)
      (centered_coord_memLp hS a j)
    rw [covariance_sub_const_left ((coord_memLp hS i).integrable (by norm_num)),
      covariance_sub_const_right ((coord_memLp hS j).integrable (by norm_num)),
      covariance_comm, covariance_eval_multivariateGaussian hS] at hc
    have hm (k : ι) : (∫ x : EuclideanSpace ℝ ι, x k - a k ∂P) = μ k - a k := by
      rw [integral_sub ((coord_memLp hS k).integrable (by norm_num)) (integrable_const _),
        hmean, integral_const]; simp
    change S j i = (∫ x : EuclideanSpace ℝ ι, (x i - a i) * (x j - a j) ∂P) -
      (∫ x : EuclideanSpace ℝ ι, x i - a i ∂P) * (∫ x : EuclideanSpace ℝ ι, x j - a j ∂P) at hc
    rw [hm, hm] at hc
    linarith
  have hi (i j : ι) : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ W i j * ((x i - a i) * (x j - a j))) P :=
    ((centered_coord_memLp hS a i).integrable_mul (centered_coord_memLp hS a j)).const_mul _
  simp_rw [expanded_loss]
  change (∫ x : EuclideanSpace ℝ ι, ∑ i, ∑ j, W i j * ((x i - a i) * (x j - a j)) ∂P) = _
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j), integral_const_mul, hterm, mul_add,
    Finset.sum_add_distrib]
  simp [Matrix.trace, Matrix.mul_apply]

end ProbabilityTheory
