/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.PoissonMarkovNetwork
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Probability.Distributions.PoissonKernel
public import MathlibExt.Probability.Statistics.ElasticNet
public import MathlibExt.Probability.Statistics.GLM.CountData.ExactTest

/-!
# Latent-factor Poisson neighbourhood regression

Žitnik and Zupan's Poisson model for gene network inference (FuseNet) fits, for each gene `s`, a
Poisson log-linear regression of its count `X_s` on the other genes, with the edge weights
written through latent factors: gene `s` has a factor `u_s ∈ ℝ^r` (the column `s` of
`U : Matrix (Fin r) V ℝ`), `W ∈ ℝ^{r×r}` models the interactions of the latent components, and
`θ_st = u_sᵀ Wᵀ W u_t`.

* `edgeWeights U W`: the matrix `(u_sᵀ Wᵀ W u_t)_{s,t}`. `edgeWeights_gram`: it equals
  `(W U)ᵀ (W U)`, so it is symmetric and positive semidefinite, of rank at most `r`.
* `nodeLaw θ U W s x`: the model's law of `X_s` given the other counts `x_t`, Poisson with mean
  `exp(θ_s + ∑_{t ≠ s} θ_st x_t)`. `nodeLaw_poisson`: its masses `μ^k e^{-μ} / k!` and its
  mean `μ`.
* `neighbourhood`, `edgeSet`: the estimated neighbourhoods `N̂(s) = {t ≠ s : θ_st ≠ 0}` and
  network `Ê = ⋃_s {(s, t) : t ∈ N̂(s)}`. `edgeSet_symm`: the weights, the network and the
  effect of one count on another gene's Poisson mean are symmetric.
* `nodeLoss`, `objective`: the nodewise negative conditional log-likelihoods and the penalized
  objective `∑_s ℓ_s + α (Reg U + Reg W)`, with the elastic-net penalty `elasticNetPenalty`
  on the columns. `objective_eq`: for every `(U, W)` it is a sum of univariate Poisson
  regression losses.
* `latentPoisson_joint`, `latentPoisson_markovGraph`: through the Poisson Markov network
  (`Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork`), the node laws are the
  conditionals of a law on `ℕ^V` iff `θ_st ≤ 0` for all `s ≠ t`; that law is then unique, and
  its Markov graph is `{(s, t) : θ_st ≠ 0}`. `latentPoisson_two_genes`: two genes with
  `θ_12 = 1` and zero intercepts, which the factorization allows, have weights
  `e^{n²} / (n!)²` at `(n, n)`, which tend to infinity.

## References

* M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions",
  *Bioinformatics* 31(12) (2015), i230–i239, Sections 3.1–3.4.
* E. Yang, P. Ravikumar, G. I. Allen and Z. Liu, "Graphical models via generalized linear
  models", *Advances in Neural Information Processing Systems* 25 (2012), Section 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology Matrix
open Cslib.MachineLearning.GraphicalModels
open Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork
open MathlibExt.Probability.Statistics.ElasticNet
open scoped NNReal ENNReal Nat

namespace Domains.Biology.Omics.LatentFactorPoissonNetwork

variable {V : Type*} [Fintype V] [LinearOrder V] {r : ℕ}

/-- **Edge weights of the latent-factor Poisson model.** For latent factors
`U : Matrix (Fin r) V ℝ`, whose column `u_s` is the factor of gene `s`, and a matrix
`W : Matrix (Fin r) (Fin r) ℝ` of interactions between the `r` latent components, the
`V × V` matrix with entries `θ_st = u_sᵀ Wᵀ W u_t`. The entries are given by the same formula
for `t = s`; the model uses only those with `t ≠ s`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3, Eq. (6). -/
def edgeWeights (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : Matrix V V ℝ :=
  Matrix.of fun s t => Uᵀ s ⬝ᵥ ((Wᵀ * W) *ᵥ Uᵀ t)

/-- **Latent-factor Poisson neighbourhood model.** Let `V` be a finite linearly ordered set of
genes, `r : ℕ` a rank, `θ : V → ℝ` intercepts, `U : Matrix (Fin r) V ℝ` the latent factors
(column `u_s` for gene `s`) and `W : Matrix (Fin r) (Fin r) ℝ`. For a gene `s` and counts
`x : V → ℕ`, the model's law of `X_s` given `X_t = x_t` for `t ≠ s` is the Poisson law
(`poissonMeasure`) with mean
$$\exp\Big(\theta_s + \sum_{t \ne s} \theta_{st} x_t\Big), \qquad
  \theta_{st} = u_s^{\top} W^{\top} W u_t \ (\texttt{edgeWeights}).$$

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3, Eq. (6), whose
intercept, written `u_s` there, is the node weight `θ_s` of its Eq. (4). -/
noncomputable def nodeLaw (θ : V → ℝ) (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (s : V) (x : V → ℕ) : Measure ℕ :=
  poissonMeasure (condMean θ (edgeWeights U W) s x)

/-- **Estimated neighbourhood in the latent-factor Poisson model.** For latent factors `U` and
`W`, the neighbourhood of a gene `s` is the set of genes `t ≠ s` with `u_sᵀ Wᵀ W u_t ≠ 0`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.4. -/
noncomputable def neighbourhood (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (s : V) :
    Finset V :=
  {t | t ≠ s ∧ edgeWeights U W s t ≠ 0}

/-- **Estimated network of the latent-factor Poisson model.** For latent factors `U` and `W`,
the set `⋃_s {(s, t) : t ∈ N̂(s)}` of ordered pairs of genes, `N̂(s)` the estimated
neighbourhood of `s` (`neighbourhood`).

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.2, Eq. (5). -/
noncomputable def edgeSet (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : Set (V × V) :=
  ⋃ s, (fun t => (s, t)) '' (neighbourhood U W s : Set V)

/-- **Nodewise loss of the latent-factor Poisson model.** For observations
`x : Fin n → V → ℕ` and a gene `s`, the average negative conditional log-likelihood
$$\ell_s = -\frac{1}{n} \sum_{i} \log P\big(X_s = x^{(i)}_s \mid X_t = x^{(i)}_t,\ t \ne s\big),$$
where `P(X_s = k | …)` is the mass of `k` under the model's node law (`nodeLaw`). For `n = 0`
the factor `1 / n` is `0`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.4, Eq. (9). -/
noncomputable def nodeLoss (θ : V → ℝ) (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ)
    (s : V) {n : ℕ} (x : Fin n → V → ℕ) : ℝ :=
  -(1 / n : ℝ) * ∑ i, Real.log ((nodeLaw θ U W s (x i)).real {x i s})

/-- **Penalized objective of the latent-factor Poisson model.** For observations
`x : Fin n → V → ℕ`, a penalty weight `α` and a mixing weight `λ`, the value at `(U, W)` of
$$\sum_{s \in V} \ell_s(U, W) + \alpha\big(\mathrm{Reg}(U) + \mathrm{Reg}(W)\big),$$
where `ℓ_s` is the nodewise loss (`nodeLoss`) and `Reg` sums over the columns `a_j` of a
matrix the elastic-net penalty `((1 - λ)/2) ‖a_j‖² + λ ‖a_j‖₁` (`elasticNetPenalty`).

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.4, Eq. (8). -/
noncomputable def objective (θ : V → ℝ) (α lam : ℝ) {n : ℕ} (x : Fin n → V → ℕ)
    (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ s, nodeLoss θ U W s x +
    α * (∑ s, elasticNetPenalty lam (Uᵀ s) + ∑ j, elasticNetPenalty lam (Wᵀ j))

/-! ### The edge weights -/

omit [Fintype V] [LinearOrder V] in
theorem edgeWeights_eq_gram (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    edgeWeights U W = (W * U)ᵀ * (W * U) := by
  have h : (W * U)ᵀ * (W * U) = Uᵀ * (Wᵀ * W) * U := by
    rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h]
  ext s t
  rw [mul_mul_apply, edgeWeights, of_apply]

omit [Fintype V] [LinearOrder V] in
theorem edgeWeights_apply (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (s t : V) :
    edgeWeights U W s t = Uᵀ s ⬝ᵥ ((Wᵀ * W) *ᵥ Uᵀ t) := rfl

omit [LinearOrder V] in
/-- **Gram form of the latent-factor Poisson edge weights.** Let `V` be a finite set of genes,
`U : Matrix (Fin r) V ℝ` the latent factors (column `u_s` for gene `s`) and
`W : Matrix (Fin r) (Fin r) ℝ`. The matrix `Θ` of edge weights `θ_st = u_sᵀ Wᵀ W u_t`
(`edgeWeights`, all `s, t` included) equals `(W U)ᵀ (W U)`; it is symmetric (`θ_st = θ_ts`),
positive semidefinite, and of rank at most `r`.

Source: M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse
distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.3 (the symmetry of the
pairwise weights of Eq. (6)). -/
theorem edgeWeights_gram (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    edgeWeights U W = (W * U)ᵀ * (W * U) ∧ (edgeWeights U W).IsSymm ∧
      (edgeWeights U W).PosSemidef ∧ (edgeWeights U W).rank ≤ r := by
  classical
  have h := edgeWeights_eq_gram U W
  have hpsd : ((W * U)ᵀ * (W * U)).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self (W * U)
  refine ⟨h, ?_, h ▸ hpsd, ?_⟩
  · rw [h]; exact isSymm_transpose_mul_self (W * U)
  · rw [h]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin r).le)

omit [Fintype V] [LinearOrder V] in
theorem edgeWeights_symm (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) (s t : V) :
    edgeWeights U W s t = edgeWeights U W t s := by
  rw [edgeWeights_eq_gram]
  exact (isSymm_transpose_mul_self (W * U)).apply t s

omit [Fintype V] [LinearOrder V] in
theorem edgeWeights_isSymm (U : Matrix (Fin r) V ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    (edgeWeights U W).IsSymm := by
  rw [edgeWeights_eq_gram]; exact isSymm_transpose_mul_self (W * U)

end Domains.Biology.Omics.LatentFactorPoissonNetwork
