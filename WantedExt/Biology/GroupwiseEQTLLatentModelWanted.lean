/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.LinearAlgebra.Matrix.WeightedScatter
public import MathlibExt.Probability.Distributions.GaussianDensity
public import MathlibExt.Probability.Distributions.Laplace

/-!
# The group-wise eQTL latent model

Cheng, Shi, Zhang and Wang's sparse graphical model for group-wise eQTL mapping. Hidden group
variables `y = A x + ε₁` link the genotypes `x` at `K` SNPs to the expression levels
`z = B y + C x + W s + μ_B + ε₂` of `N` genes, through `M` hidden groups and `H` Gaussian
confounders `s`. The entries of `A`, `B` and `C` carry Laplace priors.

The statements give the Gaussian law of the expression levels for fixed genotypes, the
negative log-likelihood of `D` samples with the `ℓ₁`-penalized objective that the maximum a
posteriori estimate minimizes, and the profiled translation `μ_B`.

## References

* W. Cheng, Y. Shi, X. Zhang and W. Wang, *Fast and robust group-wise eQTL mapping using sparse
  graphical models*, BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
  Eqs. (2)–(11), https://doi.org/10.1186/s12859-014-0421-z.
-/

@[expose] public section

namespace WantedExt.Biology.GroupwiseEQTLLatentModelWanted

open MeasureTheory ProbabilityTheory Matrix WithLp

/-- **Parameters of the group-wise eQTL latent model.** For `K` SNPs, `M` hidden groups, `N`
genes and `H` confounders: the SNP-to-group coefficients `A`, the group-to-gene coefficients
`B`, the direct SNP-to-gene coefficients `C`, the confounder coefficients `W`, the translation
vector `μB` and the noise scales `σ₁`, `σ₂`, whose squares are the variances of the two noise
vectors.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
after Eqs. (2)–(3), https://doi.org/10.1186/s12859-014-0421-z. The source's translation
vector `μ_A` of the hidden groups is `0`, as the source sets it after Eq. (7). -/
structure Parameters (K M N H : ℕ) where
  /-- The SNP-to-group coefficient matrix. -/
  A : Matrix (Fin M) (Fin K) ℝ
  /-- The group-to-gene coefficient matrix. -/
  B : Matrix (Fin N) (Fin M) ℝ
  /-- The direct SNP-to-gene coefficient matrix. -/
  C : Matrix (Fin N) (Fin K) ℝ
  /-- The confounder coefficient matrix. -/
  W : Matrix (Fin N) (Fin H) ℝ
  /-- The translation vector of the expression levels. -/
  μB : EuclideanSpace ℝ (Fin N)
  /-- The scale of the hidden-group noise. -/
  σ₁ : ℝ
  /-- The scale of the expression noise. -/
  σ₂ : ℝ

variable {K M N H : ℕ}

/-- **Hidden group variables.** For genotypes `x` and noise `ε₁`, the hidden group vector
`y = A x + ε₁`.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eq. (4) with `μ_A = 0`, https://doi.org/10.1186/s12859-014-0421-z. -/
def hiddenGroups (p : Parameters K M N H) (x : Fin K → ℝ) (ε₁ : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) :=
  toLp 2 (p.A *ᵥ x) + ε₁

/-- **Expression levels.** For genotypes `x`, hidden-group noise `ε₁`, confounders `s` and
expression noise `ε₂`, the expression vector `z = B y + C x + W s + μ_B + ε₂`, where
`y = A x + ε₁` is the hidden group vector.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eq. (5), https://doi.org/10.1186/s12859-014-0421-z. -/
def expression (p : Parameters K M N H) (x : Fin K → ℝ) (ε₁ : EuclideanSpace ℝ (Fin M))
    (s : EuclideanSpace ℝ (Fin H)) (ε₂ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  toLp 2 (p.B *ᵥ ofLp (hiddenGroups p x ε₁) + p.C *ᵥ x + p.W *ᵥ ofLp s) + p.μB + ε₂

/-- **Mean of the expression levels.** For genotypes `x`, the vector `B A x + C x + μ_B`.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function", the
law of `z` given `x` after Eq. (7) with `μ_A = 0`, https://doi.org/10.1186/s12859-014-0421-z. -/
def expressionMean (p : Parameters K M N H) (x : Fin K → ℝ) : EuclideanSpace ℝ (Fin N) :=
  toLp 2 ((p.B * p.A) *ᵥ x + p.C *ᵥ x) + p.μB

/-- **Covariance of the expression levels.** The matrix
`Σ = σ₁² B Bᵀ + W Wᵀ + σ₂² I_N`.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function", the
law of `z` given `x` after Eq. (7), and below Eq. (8),
https://doi.org/10.1186/s12859-014-0421-z. -/
def expressionCovariance (p : Parameters K M N H) : Matrix (Fin N) (Fin N) ℝ :=
  p.σ₁ ^ 2 • (p.B * p.Bᵀ) + p.W * p.Wᵀ + p.σ₂ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- **Negative log-likelihood.** For `D` samples with genotypes `x d` and expression levels
`z d`, the sum over the samples of `-log N(z d | B A x d + C x d + μ_B, Σ)`, where `N` is the
multivariate Gaussian density and `Σ` is `expressionCovariance p`. The density is `0` when `Σ`
is not positive definite, and then `Real.log 0 = 0`.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eq. (8), https://doi.org/10.1186/s12859-014-0421-z. -/
noncomputable def negLogLikelihood (p : Parameters K M N H) {D : ℕ} (x : Fin D → Fin K → ℝ)
    (z : Fin D → EuclideanSpace ℝ (Fin N)) : ℝ :=
  -∑ d, Real.log (MetaMathlibExt.multivariateGaussianPDFReal (expressionMean p (x d))
    (expressionCovariance p) (z d))

/-- **Laplace prior of the coefficients.** The product of the `Laplace(0, 1/λ)` densities of
the entries of `A`, the `Laplace(0, 1/γ)` densities of the entries of `B` and the
`Laplace(0, 1/α)` densities of the entries of `C`, at the coefficients of `p`.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function", the
priors before Eq. (4) and the prior factor of Eq. (9),
https://doi.org/10.1186/s12859-014-0421-z. -/
noncomputable def prior (lam γ α : ℝ) (p : Parameters K M N H) : ℝ :=
  (∏ i, ∏ j, laplacePDFReal 0 lam⁻¹ (p.A i j)) * (∏ i, ∏ j, laplacePDFReal 0 γ⁻¹ (p.B i j)) *
    ∏ i, ∏ j, laplacePDFReal 0 α⁻¹ (p.C i j)

/-- **Log posterior.** For `D` samples with genotypes `x d` and expression levels `z d`, the sum
over the samples of the logarithm of the Gaussian density of `z d` times the Laplace prior of
the coefficients, with the prior precisions `lam`, `γ` and `α`. As in the source's Eq. (9), the
prior enters once for every sample.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eq. (9) and the maximized objective before Eq. (10),
https://doi.org/10.1186/s12859-014-0421-z. -/
noncomputable def logPosterior (lam γ α : ℝ) (p : Parameters K M N H) {D : ℕ}
    (x : Fin D → Fin K → ℝ) (z : Fin D → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ d, Real.log
    (MetaMathlibExt.multivariateGaussianPDFReal (expressionMean p (x d))
      (expressionCovariance p) (z d) * prior lam γ α p)

/-- **`ℓ₁`-penalized objective.** For `D` samples, the negative log-likelihood plus
`D (λ ‖A‖₁ + γ ‖B‖₁ + α ‖C‖₁)`, where `‖·‖₁` is the sum of the absolute values of the entries.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eq. (10), https://doi.org/10.1186/s12859-014-0421-z. -/
noncomputable def objective (lam γ α : ℝ) (p : Parameters K M N H) {D : ℕ}
    (x : Fin D → Fin K → ℝ) (z : Fin D → EuclideanSpace ℝ (Fin N)) : ℝ :=
  negLogLikelihood p x z +
    D * (lam * ∑ i, ∑ j, |p.A i j| + γ * ∑ i, ∑ j, |p.B i j| + α * ∑ i, ∑ j, |p.C i j|)

/-- **Law of the expression levels.** Fix genotypes `x`. Let the hidden-group noise `ε₁` have law
`N(0, σ₁² I_M)`, the confounders `s` law `N(0, I_H)` and the expression noise `ε₂` law
`N(0, σ₂² I_N)`, with `ε₁`, `s` and `ε₂` independent. Then the expression levels
`z = B (A x + ε₁) + C x + W s + μ_B + ε₂` have the Gaussian law with mean `B A x + C x + μ_B`
and covariance `σ₁² B Bᵀ + W Wᵀ + σ₂² I_N`. The source does not state the independence of `ε₁`,
`s` and `ε₂`; its derivation of the law uses it.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eqs. (4)–(7) and the law of `z` given `x` after Eq. (7), with `μ_A = 0`,
https://doi.org/10.1186/s12859-014-0421-z. -/
theorem_wanted hasLaw_expression (p : Parameters K M N H) (x : Fin K → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε₁ : Ω → EuclideanSpace ℝ (Fin M)} {s : Ω → EuclideanSpace ℝ (Fin H)}
    {ε₂ : Ω → EuclideanSpace ℝ (Fin N)}
    (hε₁ : HasLaw ε₁ (multivariateGaussian 0 (p.σ₁ ^ 2 • (1 : Matrix (Fin M) (Fin M) ℝ))) P)
    (hs : HasLaw s (multivariateGaussian 0 (1 : Matrix (Fin H) (Fin H) ℝ)) P)
    (hε₂ : HasLaw ε₂ (multivariateGaussian 0 (p.σ₂ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ))) P)
    (hε₁s : IndepFun ε₁ s P) (hε₁sε₂ : IndepFun (fun ω => (ε₁ ω, s ω)) ε₂ P) :
    HasLaw (fun ω => expression p x (ε₁ ω) (s ω) (ε₂ ω))
      (multivariateGaussian (expressionMean p x) (expressionCovariance p)) P

/-- **The maximum a posteriori estimate minimizes the `ℓ₁`-penalized objective.** Fix `D`
samples with genotypes `x d` and expression levels `z d`, positive prior precisions `lam`, `γ`
and `α`, and a set `S` of parameters whose covariances `Σ = σ₁² B Bᵀ + W Wᵀ + σ₂² I_N` are
positive definite. Then, for every parameter in `S`:

1. the negative log-likelihood is
   `D N / 2 · log (2π) + D / 2 · log det Σ + 1/2 ∑_d (z d - μ_d)ᵀ Σ⁻¹ (z d - μ_d)`, where
   `μ_d = B A x d + C x d + μ_B`;
2. the log posterior is minus the `ℓ₁`-penalized objective plus
   `D (M K log (lam / 2) + N M log (γ / 2) + N K log (α / 2))`, which depends on no parameter;
3. it maximizes the log posterior over `S` exactly when it minimizes the `ℓ₁`-penalized
   objective over `S`.

The prior is the product of the entrywise Laplace densities. The source's Eq. (9) writes their
normalizing factors `λ / 2`, `γ / 2` and `α / 2` once instead of once per entry; the constant of
item 2 counts one per entry. The source does not prove item 2's constant, which does not change
the maximizers.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function",
Eqs. (8)–(10), https://doi.org/10.1186/s12859-014-0421-z. -/
theorem_wanted mapEstimate_minimizes_objective {D : ℕ} (lam γ α : ℝ)
    (hlam : 0 < lam) (hγ : 0 < γ) (hα : 0 < α)
    (x : Fin D → Fin K → ℝ) (z : Fin D → EuclideanSpace ℝ (Fin N))
    (S : Set (Parameters K M N H)) (hS : ∀ p ∈ S, (expressionCovariance p).PosDef) :
    ∀ p ∈ S,
      negLogLikelihood p x z =
          (D : ℝ) * N / 2 * Real.log (2 * Real.pi) +
            (D : ℝ) / 2 * Real.log (expressionCovariance p).det +
            1 / 2 * ∑ d, ofLp (z d - expressionMean p (x d)) ⬝ᵥ
              (expressionCovariance p)⁻¹ *ᵥ ofLp (z d - expressionMean p (x d)) ∧
        logPosterior lam γ α p x z =
          -objective lam γ α p x z +
            D * (M * K * Real.log (lam / 2) + N * M * Real.log (γ / 2) +
              N * K * Real.log (α / 2)) ∧
        (IsMaxOn (fun q => logPosterior lam γ α q x z) S p ↔
          IsMinOn (fun q => objective lam γ α q x z) S p)

/-- **Profiling the translation vector.** Fix the parameters `p` except their translation vector,
with positive definite covariance `Σ = σ₁² B Bᵀ + W Wᵀ + σ₂² I_N`, and `D` samples with
genotypes `x d` and expression levels `z d`. Let `μ̂` be the mean of the residuals
`z d - B A x d - C x d`, and let `x̄` and `z̄` be the sample means of the genotypes and the
expression levels. Then `μ̂` minimizes the negative log-likelihood over all translation
vectors, and the minimum is
`D N / 2 · log (2π) + D / 2 · log det Σ + 1/2 ∑_d v_dᵀ Σ⁻¹ v_d`, where
`v_d = z d - z̄ - (B A + C) (x d - x̄)`.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Methods, "Objective function", the
expression of `μ_B` after Eq. (10) and Eq. (11), https://doi.org/10.1186/s12859-014-0421-z. -/
theorem_wanted profiled_negLogLikelihood {D : ℕ} (p : Parameters K M N H)
    (hcov : (expressionCovariance p).PosDef) (x : Fin D → Fin K → ℝ)
    (z : Fin D → EuclideanSpace ℝ (Fin N)) :
    let μhat := MetaMathlibExt.weightedMean (fun _ => (1 : ℝ))
      (fun d => z d - toLp 2 ((p.B * p.A) *ᵥ x d + p.C *ᵥ x d))
    let xbar : Fin K → ℝ := (D : ℝ)⁻¹ • ∑ d, x d
    let zbar : EuclideanSpace ℝ (Fin N) := (D : ℝ)⁻¹ • ∑ d, z d
    let v : Fin D → Fin N → ℝ := fun d => ofLp (z d - zbar) - (p.B * p.A + p.C) *ᵥ (x d - xbar)
    IsMinOn (fun μ => negLogLikelihood { p with μB := μ } x z) Set.univ μhat ∧
      negLogLikelihood { p with μB := μhat } x z =
        (D : ℝ) * N / 2 * Real.log (2 * Real.pi) +
          (D : ℝ) / 2 * Real.log (expressionCovariance p).det +
          1 / 2 * ∑ d, v d ⬝ᵥ (expressionCovariance p)⁻¹ *ᵥ v d

end WantedExt.Biology.GroupwiseEQTLLatentModelWanted
