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

/-- **Joint law of latent scores and multi-view observations in iCluster.** For `q + 1` proposed
groups and `n` matched observations, draw independent column pairs `(zⱼ, εⱼ)`. In each pair the
standard Gaussian score `zⱼ` and centered Gaussian noise `εⱼ` with covariance `diag(ψ)` are
independent, with each `ψᵢ > 0`. Set `xⱼ = W zⱼ + εⱼ`. The law returns the latent matrix with
columns `zⱼ` together with each view's rows of the observed matrix with columns `xⱼ`. A column uses
one score across all views; views can have different row counts. Labels are not part of the law.

Source: R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §§2.2–2.4,
equation (6), <https://doi.org/10.1093/bioinformatics/btp543>. -/
def iClusterModel {T d q : ℕ} (m : Model T d q) (n : ℕ) :
    Measure (Matrix (Fin q) (Fin n) ℝ × ((t : Fin T) → Matrix {i // m.view i = t} (Fin n) ℝ)) :=
  (m.sampleLaw n).map fun u => (Matrix.of fun k j => (u j).1 k,
    fun _ => Matrix.of fun i j => m.observe (u j) i.val)

private theorem measurable_jointArray {T d q n : ℕ} (m : Model T d q) :
    Measurable (fun (u : Fin n → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)) =>
      (Matrix.of (fun k j => (u j).1 k), fun (t : Fin T) =>
        Matrix.of fun (i : {i // m.view i = t}) j => m.observe (u j) i.val)) := by
  have ho := m.measurable_observe
  apply Measurable.prodMk
  · apply Measurable.of_eval; intro k
    apply Measurable.of_eval; intro j
    simp only [Matrix.of_apply]
    fun_prop
  · apply Measurable.of_eval; intro t
    apply Measurable.of_eval; intro i
    apply Measurable.of_eval; intro j
    simp only [Matrix.of_apply]
    fun_prop

/-- **Law of one observed entry.** Projecting the joint array law to the entry
in feature row `i` of view `t` and column `j` gives the centered Gaussian with variance
`∑ₖ Wᵢₖ² + ψᵢ`, the squared length of the loading row plus the noise variance of the feature. -/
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
  rw [Measure.map_map (by fun_prop) (measurable_jointArray m)]
  rw [← hentry]
  exact (he.comp (hobs.comp hj)).map_eq

open ProbabilityTheory Matrix
/-- **Covariance of latent and observed entries.** Under the joint output law, the covariance
between latent coordinate `k` of column `j` and feature `i` of column `j'` is the loading `Wᵢₖ`
when `j = j'` and zero otherwise. -/
theorem iClusterModel_latent_observed_covariance {T d q n : ℕ} (m : Model T d q)
    (k : Fin q) (t : Fin T) (i : {i // m.view i = t}) (j j' : Fin n) :
    cov[fun p => p.1 k j, fun p => p.2 t i j'; iClusterModel m n] =
      if j = j' then m.W i k else 0 := by
  let U := EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)
  let z := fun (a : Fin q) (u : U) => u.1 a
  let x := fun (u : U) => m.observe u i
  let e := fun (u : U) => u.2 i
  have ho := m.measurable_observe
  have hmz : ∀ a, Measurable (z a) := fun _ => by dsimp [z, U]; fun_prop
  have hmx : Measurable x := by dsimp [x]; fun_prop
  have hZ : MeasurePreserving Prod.fst m.columnLaw
      (multivariateGaussian 0 (1 : Matrix (Fin q) (Fin q) ℝ)) := by
    rw [multivariateGaussian_zero_one]; exact measurePreserving_fst
  have hE : MeasurePreserving Prod.snd m.columnLaw (multivariateGaussian 0 (diagonal m.ψ)) :=
    measurePreserving_snd
  have hz (a : Fin q) : MemLp (z a) 2 m.columnLaw :=
    (hZ.hasLaw.hasGaussianLaw.map_fun (EuclideanSpace.proj a)).memLp_two
  have hObs : HasLaw m.observe (multivariateGaussian 0 m.covariance) m.columnLaw :=
    ⟨ho.aemeasurable, m.map_observe⟩
  have hx : MemLp x 2 m.columnLaw :=
    (hObs.hasGaussianLaw.map_fun (EuclideanSpace.proj i.val)).memLp_two
  have he : MemLp e 2 m.columnLaw :=
    (hE.hasLaw.hasGaussianLaw.map_fun (EuclideanSpace.proj i.val)).memLp_two
  have hj (b : Fin n) : MeasurePreserving (Function.eval b) (m.sampleLaw n) m.columnLaw :=
    measurePreserving_eval (fun _ : Fin n => m.columnLaw) b
  unfold iClusterModel
  rw [covariance_map_fun (by fun_prop) (by fun_prop) (measurable_jointArray m).aemeasurable]
  change cov[fun u => z k (u j), fun u => x (u j'); m.sampleLaw n] = _
  split_ifs with h
  · subst j'
    have hc := covariance_map_fun (hmz k).aestronglyMeasurable hmx.aestronglyMeasurable
      (hj j).measurable.aemeasurable (μ := m.sampleLaw n)
    rw [(hj j).map_eq] at hc
    rw [← hc]
    let w := fun (u : U) => ∑ b, m.W i b * z b u
    have hx' : x = w + e := funext fun u => m.observe_view t i u
    have hw (b : Fin q) : MemLp (fun u => m.W i b * z b u) 2 m.columnLaw := (hz b).const_mul _
    have hind : IndepFun Prod.fst Prod.snd m.columnLaw :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    have hze : IndepFun (z k) e m.columnLaw := hind.comp
      (φ := fun v : EuclideanSpace ℝ (Fin q) => v k)
      (ψ := fun v : EuclideanSpace ℝ (Fin d) => v i) (by fun_prop) (by fun_prop)
    have hzz (b : Fin q) : cov[z k, z b; m.columnLaw] = (1 : Matrix (Fin q) (Fin q) ℝ) k b := by
      have hcov := covariance_eval_multivariateGaussian (μ := 0) (S := 1) PosSemidef.one k b
      rw [← hZ.map_eq, covariance_map_fun (by fun_prop) (by fun_prop) hZ.measurable.aemeasurable]
        at hcov
      exact hcov
    have hw' : MemLp w 2 m.columnLaw := memLp_finsetSum Finset.univ fun b _ => hw b
    rw [hx', covariance_add_right (hz k) hw' he, hze.covariance_eq_zero (hz k) he, add_zero]
    simp only [w, covariance_fun_sum_right hw (hz k), covariance_const_mul_right, hzz]
    simp [Matrix.one_apply]
  · have hi := iIndepFun_pi (μ := fun _ : Fin n => m.columnLaw) (X := fun _ => id)
      (fun _ => aemeasurable_id)
    have hind : IndepFun (fun u => z k (u j)) (fun u => x (u j')) (m.sampleLaw n) :=
      (hi.indepFun h).comp (hmz k) hmx
    exact hind.covariance_eq_zero ((hz k).comp_measurePreserving (hj j))
      (hx.comp_measurePreserving (hj j'))

end Cslib.MachineLearning.LatentVariable
