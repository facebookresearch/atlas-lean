/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LatentVariable.SharedGaussianScores

/-!
# The iCluster joint array model

The shared-score model with its original row-by-feature, column-by-observation orientation.
Estimation of loadings and variances and clustering of fitted scores are separate operations.
-/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.LatentVariable

open MeasureTheory SharedGaussianScores

/-- **iCluster joint latent-variable model.** For `q + 1` groups and `n` matched observations,
return the joint law of the `q × n` latent matrix and the view-specific observed matrices.
Feature rows in each view may differ in number, but column `j` uses one common standard Gaussian
vector in every view. Its loading matrix and positive diagonal noise variances are the rows
assigned to that view; noise is independent across views and independent of the latent score.
Columns are independent. There is no intercept, and the labels are not part of this law.

Source: R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), 2906–2912, §§2.2–2.4,
equation (6), <https://doi.org/10.1093/bioinformatics/btp543>. -/
def iClusterModel {T d q : ℕ} (m : Model T d q) (n : ℕ) :
    Measure (Matrix (Fin q) (Fin n) ℝ × ((t : Fin T) → Matrix {i // m.view i = t} (Fin n) ℝ)) :=
  (m.sampleLaw n).map fun u => (Matrix.of fun k j => (u j).1 k,
    fun _ => Matrix.of fun i j => m.observe (u j) i.val)

/-- Projecting the joint array law to a single observed entry gives the centered Gaussian with
variance equal to its loading row's squared length plus the feature's noise variance. -/
theorem iClusterModel_entry {T d q n : ℕ} (m : Model T d q) (t : Fin T) (i : {i // m.view i = t})
    (j : Fin n) : (iClusterModel m n).map (fun p => p.2 t i j) =
      ProbabilityTheory.gaussianReal 0 ((∑ k, (m.W i k)^2) + m.ψ i).toNNReal := by
  have ho := m.measurable_observe
  have hentry : m.covariance i i = (∑ k, (m.W i k)^2) + m.ψ i := by
    simp only [Model.covariance, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply_eq, pow_two]
  have he := ProbabilityTheory.measurePreserving_eval_multivariateGaussian (μ := 0)
    m.covariance_posDef.posSemidef (i := i.val)
  have hobs : MeasurePreserving m.observe m.columnLaw
      (ProbabilityTheory.multivariateGaussian 0 m.covariance) := ⟨ho, m.map_observe⟩
  have hj := measurePreserving_eval (fun _ : Fin n => m.columnLaw) j
  unfold iClusterModel
  rw [Measure.map_map (by fun_prop) (by
    apply Measurable.prodMk
    · apply Measurable.of_eval; intro k
      apply Measurable.of_eval; intro j
      simp only [Matrix.of_apply]
      fun_prop
    · apply Measurable.of_eval; intro t
      apply Measurable.of_eval; intro i
      apply Measurable.of_eval; intro j
      simp only [Matrix.of_apply]
      fun_prop)]
  rw [← hentry]
  exact (he.comp (hobs.comp hj)).map_eq

end Cslib.MachineLearning.LatentVariable
