/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.LatentVariable.ICluster
public import CSLibExt.MachineLearning.KMeans

@[expose] public noncomputable section

namespace Cslib.MachineLearning.LatentVariable

open MeasureTheory ProbabilityTheory Matrix SharedGaussianScores

/-- **Fixed number of sparse EM updates for the iCluster model.** For a stacked data matrix
`X` with `n` columns, a lasso threshold `λ ≥ 0` and initial parameters (a platform for each
feature row, loadings `W` and noise variances `ψᵢ > 0`), round `0` returns the initial
parameters and round `r + 1` applies one sparse EM update to the parameters after round `r`.
One update forms the posterior mean `M = AX` of the scores, with `A = Wᵀ(WWᵀ + diag(ψ))⁻¹`,
and the expected scatter `S = n(I − AW) + MMᵀ`; it takes the diagonal entries of
`(XXᵀ − WMXᵀ)/n` as the new variances, replaces each entry `b` of `XMᵀS⁻¹` by
`sign(b) max(|b| − λ, 0)` and rescales each resulting column to unit Euclidean norm. An update
is undefined for empty data, a singular `S`, a nonpositive new variance or a zero thresholded
column, and every later round is then undefined too. The source iterates until convergence;
here the number of rounds is an argument, and neither convergence nor maximization of the EM
objective is asserted.

Source: R. Shen, A. B. Olshen and M. Ladanyi, Bioinformatics 25 (2009), §2.4,
<https://doi.org/10.1093/bioinformatics/btp543>. -/
def iClusterFit {T d q n : ℕ} (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (initial : Model T d q) : ℕ → Option (Model T d q)
  | 0 => some initial
  | r + 1 => (iClusterFit lam X initial r).bind (fun current => current.sparseStep lam X)

/-- **Fitted iCluster model, its posterior scores and a k-means run on the scores.**
There are `n` matched tumour columns, `T` platforms, `d` stacked feature rows and `K - 1`
shared latent coordinates, with `K > 0`. Platform rows are fibers of `view`, allowing
unequal feature counts. Centered data use no intercept; Gaussian samples need not have
exactly zero empirical row means. Noise variances are strictly positive, as required by
`Model`, so the covariance is invertible without a rank condition on the loadings.

The output contains fitted parameters, their posterior-score matrix, and a Lloyd k-means
run with `K` labels. Its defining conditions specify the common latent matrix, the platform
factor equations, independent standard-Gaussian latent columns, independent diagonal-Gaussian
noise columns independent of the latent array and across platforms, and the stacked Gaussian
law with covariance `W Wᵀ + diag(ψ)`. The posterior mean conditioned on the whole observed
array is `Wᵀ (W Wᵀ + diag(ψ))⁻¹ X` almost surely under the fixed-parameter law of the fitted
model; fitted scores of the supplied data use this same matrix formula.

Fitting uses `rounds` sparse EM updates and the posterior-expectation objective minus the
lasso penalty on loadings. The domain requires successful updates; zero rounds retain the
initial model. The threshold-and-normalize update is not asserted to be an exact maximizer.
K-means starts from the supplied labels and centers; labels may be empty and no global
optimality or convergence claim is imposed.

Source: R. Shen, A. B. Olshen and M. Ladanyi, "Integrative clustering of multiple genomic
data types using a joint latent variable model with application to breast and lung cancer
subtype analysis", Bioinformatics 25 (2009), 2906–2912, §§2.2–2.4,
<https://doi.org/10.1093/bioinformatics/btp543>.

Source: K. A. Hoadley, C. Yau, T. Hinoue et al., "Cell-of-origin patterns dominate the
molecular classification of 10,000 tumors from 33 types of cancer", Cell 173 (2018),
291–304, STAR Methods "Integrative clustering with iCluster",
<https://doi.org/10.1016/j.cell.2018.03.022>. -/
def_wanted iClusterJointLatentVariableModel {T d n K : ℕ} (hK : 0 < K)
    (lam : NNReal) (X : Matrix (Fin d) (Fin n) ℝ)
    (initial : Model T d (K - 1)) (rounds : ℕ)
    (hfit : ∃ fitted, iClusterFit lam X initial rounds = some fitted)
    (a₀ : Fin n → Fin K) (c₀ : Fin K → EuclideanSpace ℝ (Fin (K - 1))) :
    {out : Model T d (K - 1) × Matrix (Fin (K - 1)) (Fin n) ℝ ×
        (ℕ → Fin n → Fin K) × (ℕ → Fin K → EuclideanSpace ℝ (Fin (K - 1))) //
      let fitted := out.1
      let scores := out.2.1
      let as := out.2.2.1
      let cs := out.2.2.2
      let U := EuclideanSpace ℝ (Fin (K - 1)) × EuclideanSpace ℝ (Fin d)
      let μ := fitted.sampleLaw n
      let A := fun (u : Fin n → U) j => fitted.observe (u j)
      let Z := fun (u : Fin n → U) => Matrix.of fun k j => (u j).1 k
      let Y := fun (u : Fin n → U) => Matrix.of fun i j => A u j i
      let Xₜ := fun (u : Fin n → U) t =>
        Matrix.of fun (i : {i // fitted.view i = t}) j => Y u i j
      let Wₜ := fun t => Matrix.of fun (i : {i // fitted.view i = t}) k => fitted.W i k
      let Eₜ := fun (u : Fin n → U) t =>
        Matrix.of fun (i : {i // fitted.view i = t}) j => (u j).2 i
      let points := fun j => WithLp.toLp 2 (scores.col j)
      iClusterFit lam X initial rounds = some fitted ∧
      fitted.view = initial.view ∧
      iClusterModel fitted n = μ.map (fun u => (Z u, Xₜ u)) ∧
      (∀ u t, Xₜ u t = Wₜ t * Z u + Eₜ u t) ∧
      μ.map (fun u j => (u j).1) =
        Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin (K - 1)))) ∧
      μ.map (fun u j => (u j).2) =
        Measure.pi (fun _ : Fin n => multivariateGaussian 0 (diagonal fitted.ψ)) ∧
      (∀ t, μ.map (fun u j => WithLp.toLp 2 ((Eₜ u t).col j)) =
        Measure.pi (fun _ : Fin n => multivariateGaussian 0
          (diagonal (fun i : {i // fitted.view i = t} => fitted.ψ i)))) ∧
      IndepFun (fun u j => (u j).1) (fun u j => (u j).2) μ ∧
      iIndepFun (fun t (u : Fin n → U) =>
        fun j (i : {i // fitted.view i = t}) => (u j).2 i) μ ∧
      fitted.covariance = fitted.W * fitted.Wᵀ + diagonal fitted.ψ ∧
      fitted.covariance.PosDef ∧
      μ.map A = Measure.pi (fun _ : Fin n => multivariateGaussian 0 fitted.covariance) ∧
      μ[fun u j => (u j).1 | MeasurableSpace.comap A inferInstance] =ᵐ[μ]
        (fun u j => WithLp.toLp 2
          (((fitted.Wᵀ * (fitted.W * fitted.Wᵀ + diagonal fitted.ψ)⁻¹) * Y u).col j)) ∧
      (∀ current candidate : Model T d (K - 1),
        current.emObjective candidate lam X =
          (∑ j, ∫ z, candidate.completeCriterion 0
            (Matrix.of fun i (_ : Fin 1) => X i j)
            (Matrix.of fun k (_ : Fin 1) => z k)
            ∂multivariateGaussian (current.score (WithLp.toLp 2 (X.col j)))
              (1 - current.Wᵀ * current.covariance⁻¹ * current.W)) -
          (lam : ℝ) * ∑ i, ∑ k, abs (candidate.W i k)) ∧
      scores = fitted.fittedScores X ∧
      scores = (fitted.Wᵀ * (fitted.W * fitted.Wᵀ + diagonal fitted.ψ)⁻¹) * X ∧
      as 0 = a₀ ∧ cs 0 = c₀ ∧ KMeans.IsRun points as cs}

end Cslib.MachineLearning.LatentVariable
