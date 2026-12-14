/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.Probability.Statistics.MixedModelEquations
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Domains.Biology.StatisticalGenetics.MixedModel
public import MathlibExt.Probability.Distributions.GaussianConditioning
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Dynamical BLUP update of mean reaction-norm parameters

In the dynamical BLUP model of reaction-norm evolution, individual $i$ has, for each of $p$
traits, an intercept $\bar a + a' + v$ and slopes $\bar b + b' + \eta$ on environmental cues
$u_t$: population means $\bar a, \bar b$, additive genetic deviations $x_i = (a'_i, b'_i)$ with
covariance $G$, and non-additive deviations with covariance $E$. Its phenotypes are
$y_i = \bar y_t + Z_t x_i + e_i$ with $Z_t = [I_p\ \ I_p \otimes u_t^\top]$ and residual covariance
$R_t = Z_t E Z_t^\top$. Henderson's mixed-model equations give BLUP predictions $\hat x_i$ of the
additive deviations, and the change of their mean from the parents to the offspring after
selection, weighted by the relative fitnesses $w_i$, updates the mean parameters.

## Main results

- `offspring_mean_sub_eq_cov`: when the predictions show no fitness-weighted change from parents
  to descendants (Assumption 7), the change of the mean of a prediction from parents to offspring
  is the covariance of relative fitness with it (Robertson's secondary theorem).
- `update_eq_selectionGradient`: for unrelated individuals that change is
  $G Z^\top P_{yy}^{-1} \operatorname{cov}(w, y)$ with $P_{yy} = Z (G + E) Z^\top$.
- `update_eq_breeder`: without plasticity it is the multivariate breeder's equation
  $G (G + E)^{-1} \operatorname{cov}(w, y)$.
- `cov_params_eq_of_selection_on_traits`: for Gaussian parameters $\theta$ and fitness depending
  on the traits $y = Z\theta$ alone, $\operatorname{cov}(w, \theta) =
  P Z^\top P_{yy}^{-1} \operatorname{cov}(w, y)$ with $P = G + E$, and the breeder's equation in
  parameter form, $G P^{-1} \operatorname{cov}(w, \theta)$, equals the selection-gradient form.

## Notes

The covariances over a finite population have divisor $n$, as in the Price equation
`MathlibExt.Biology.PopulationGenetics.Selection.price`, which `offspring_mean_sub_eq_cov`
specializes to relative fitnesses. The predictions solve `IsMMESolution` for the stacked model;
with $A = I_n$, `isMMESolution_iff` gives $\hat x_i = G Z^\top P_{yy}^{-1}(y_i - \hat{\bar y})$
for the fixed-effect estimate $\hat{\bar y}$, which drops out of the covariance with fitness. The
population identity applies `condExp_mixedModel` twice, to the additive deviations with the
non-additive ones as residual and the other way round:
$\mathbb{E}[\theta - \bar\theta \mid y] = P Z^\top P_{yy}^{-1}(y - Z\bar\theta)$.

Not stated here: that in a finite population the breeder's equation in parameter form and the
selection-gradient form differ by a term that vanishes as the population size tends to infinity,
the estimation of $G$ and $R_t$, and the simulations.

## References

- R. Ergon, "Dynamical BLUP modeling of reaction norm evolution, accommodating changing
  environments, overlapping generations, and multivariate data", Ecology and Evolution 13(7)
  (2023), e10194, doi:10.1002/ece3.10194: Section 2 (equations (1)–(14), Assumption 7 and
  Theorems 1–4) and Appendices A and B.
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.DynamicalBLUP

open Finset Matrix
open scoped Kronecker BigOperators
open MathlibExt.Biology.StatisticalGenetics.MixedModel

variable {ι : Type*} [Fintype ι]

/-- **Robertson's secondary theorem for the dynamical BLUP update.** Let finitely many parents
$i$ have relative fitnesses $w_i$ with mean $1$ and real values $\hat z'_i$ and
$\hat z'^{\,\mathrm{desc}}_i$ (a component of the BLUP prediction of the additive deviations of
the reaction-norm parameters of $i$, and the mean of that component over the descendants of $i$
after selection but before reproduction). Let $\bar z^{\mathrm{parents}}$ be the mean of the
$\hat z'_i$ and $\bar z^{\mathrm{offspring}} = \sum_i w_i \hat z'^{\,\mathrm{desc}}_i / \sum_i w_i$,
and suppose that the mean of $w_i (\hat z'^{\,\mathrm{desc}}_i - \hat z'_i)$ over the parents is
$0$ (Assumption 7). Then $\bar z^{\mathrm{offspring}} - \bar z^{\mathrm{parents}} =
\operatorname{cov}(w, \hat z')$, the mean over the parents of
$(w_i - \bar w)(\hat z'_i - \bar z^{\mathrm{parents}})$ with $\bar w = 1$ the mean fitness.

Source: R. Ergon, "Dynamical BLUP modeling of reaction norm evolution, accommodating changing
environments, overlapping generations, and multivariate data", Ecology and Evolution 13(7) (2023),
e10194, Section 2.5: equation (9), Assumption 7 and Theorem 1, equation (10), with which the
source updates each mean reaction-norm parameter by this change. The statement for arbitrary real
values $\hat z'_i$ is derived here. -/
theorem offspring_mean_sub_eq_cov {w z zd : ι → ℝ} (hw : 𝔼 i, w i = 1)
    (h7 : 𝔼 i, w i * (zd i - z i) = 0) :
    (∑ i, w i * zd i) / ∑ i, w i - 𝔼 i, z i = 𝔼 i, (w i - 𝔼 j, w j) * (z i - 𝔼 j, z j) := by
  have hsum : ∑ i, w i ≠ 0 := by
    intro h
    rw [Fintype.expect_eq_sum_div_card, h, zero_div] at hw
    exact zero_ne_one hw
  have h := MathlibExt.Biology.PopulationGenetics.Selection.price w z zd hsum
  rw [h7, add_zero, hw, one_mul] at h
  rw [hw]
  exact h

/-- A constant shift of the second argument does not change a covariance. -/
private theorem cov_sub_const [Nonempty ι] (w f : ι → ℝ) (c : ℝ) :
    𝔼 i, (w i - 𝔼 j, w j) * (f i - c) = 𝔼 i, (w i - 𝔼 j, w j) * f i := by
  simp_rw [mul_sub]
  rw [expect_sub_distrib, ← expect_mul, expect_sub_distrib, Fintype.expect_const, sub_self,
    zero_mul, sub_zero]

/-- The covariance is linear in its second argument. -/
private theorem cov_sum_mul {τ : Type*} [Fintype τ] [Nonempty ι] (w : ι → ℝ) (a : τ → ℝ)
    (y : ι → τ → ℝ) (b : τ → ℝ) :
    𝔼 i, (w i - 𝔼 j, w j) * ((∑ j, a j * (y i j - b j)) - 𝔼 i', ∑ j, a j * (y i' j - b j)) =
      ∑ j, a j * 𝔼 i, (w i - 𝔼 i', w i') * (y i j - 𝔼 i', y i' j) := by
  rw [cov_sub_const]
  simp_rw [mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h1 := cov_sub_const w (fun i => y i j) (b j)
  have h2 := cov_sub_const w (fun i => y i j) (𝔼 i', y i' j)
  rw [h2, ← h1, mul_expect]
  exact expect_congr rfl fun i _ => by ring

variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [DecidableEq ι]

/-- The BLUP of unrelated individuals in the stacked model. -/
private theorem blup_apply {Z : Matrix τ κ ℝ} {G E : Matrix κ κ ℝ} (hG : G.PosDef)
    (hR : (Z * E * Zᵀ).PosDef) (y : ι → τ → ℝ) (b : τ → ℝ) (x : ι → κ → ℝ)
    (hmme : IsMMESolution (Matrix.of fun (ji : τ × ι) (j : τ) => if ji.1 = j then (1 : ℝ) else 0)
      (Z ⊗ₖ (1 : Matrix ι ι ℝ)) (G ⊗ₖ (1 : Matrix ι ι ℝ)) ((Z * E * Zᵀ) ⊗ₖ (1 : Matrix ι ι ℝ))
      (fun ji => y ji.2 ji.1) b (fun ki => x ki.2 ki.1)) (i : ι) (k : κ) :
    x i k = ∑ j, (G * Zᵀ * (Z * (G + E) * Zᵀ)⁻¹) k j * (y i j - b j) := by
  have hG' : (G ⊗ₖ (1 : Matrix ι ι ℝ)).PosDef := hG.kronecker PosDef.one
  have hR' : ((Z * E * Zᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)).PosDef := hR.kronecker PosDef.one
  have hu := ((isMMESolution_iff hG' hR' _ _ _).1 hmme).2
  have hV : phenCov (Z ⊗ₖ (1 : Matrix ι ι ℝ)) (G ⊗ₖ (1 : Matrix ι ι ℝ))
      ((Z * E * Zᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)) = (Z * (G + E) * Zᵀ) ⊗ₖ (1 : Matrix ι ι ℝ) := by
    unfold phenCov
    rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, ← add_kronecker, Matrix.mul_add, Matrix.add_mul]
  have hK : G ⊗ₖ (1 : Matrix ι ι ℝ) * (Z ⊗ₖ (1 : Matrix ι ι ℝ))ᵀ *
      (phenCov (Z ⊗ₖ (1 : Matrix ι ι ℝ)) (G ⊗ₖ (1 : Matrix ι ι ℝ))
        ((Z * E * Zᵀ) ⊗ₖ (1 : Matrix ι ι ℝ)))⁻¹ =
      (G * Zᵀ * (Z * (G + E) * Zᵀ)⁻¹) ⊗ₖ (1 : Matrix ι ι ℝ) := by
    rw [hV, inv_kronecker, inv_one, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hK] at hu
  have := congrFun hu (k, i)
  simp only at this
  rw [this, mulVec, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single i]
  · simp [mulVec, dotProduct]
  · intro i' _ hi'
    simp [Ne.symm hi']
  · simp

/-- **Selection-gradient form of the dynamical BLUP update.** Let finitely many unrelated
individuals $i$ (additive relationship matrix $A = I_n$, with $n$ their number) have relative
fitnesses $w_i$ with mean $1$ and phenotype vectors $y_i \in \mathbb{R}^p$, for a finite set of
$p$ traits. Let $Z$ be a real $p \times m$ matrix, for a finite set of $m$ reaction-norm
parameters, let $G$ be a positive definite real $m \times m$ matrix (the additive genetic
covariance of the parameters), and let $E$ be a real $m \times m$ matrix (the covariance of their
non-additive effects) with $R = Z E Z^\top$ positive definite (the residual covariance of the
traits). Let $\hat{\bar y} \in \mathbb{R}^p$ and $\hat x_i \in \mathbb{R}^m$ solve Henderson's
mixed-model equations for the stacked model $y = X \bar y + (Z \otimes I_n) x + e$, with $y$ and
$x$ stacked trait by trait and parameter by parameter, fixed-effect design $X = I_p \otimes 1_n$,
random-effect covariance $G \otimes I_n$ and residual covariance $R \otimes I_n$. Let
$\hat x^{\mathrm{desc}}_i \in \mathbb{R}^m$ (the means of the predictions over the descendants of
$i$), and suppose that for every parameter $k$ the mean over the individuals of
$w_i (\hat x^{\mathrm{desc}}_{i,k} - \hat x_{i,k})$ is $0$ (Assumption 7). Then for every $k$,
$\sum_i w_i \hat x^{\mathrm{desc}}_{i,k} / \sum_i w_i - \frac{1}{n} \sum_i \hat x_{i,k} =
\big(G Z^\top P_{yy}^{-1} \operatorname{cov}(w, y)\big)_k$, where $P_{yy} = Z (G + E) Z^\top$ and
$\operatorname{cov}(w, y) \in \mathbb{R}^p$ has entries the means over the individuals of
$(w_i - \bar w)(y_{i,j} - \bar y_j)$, with $\bar w$ and $\bar y_j$ the means of the fitnesses and
of trait $j$.

Source: R. Ergon, "Dynamical BLUP modeling of reaction norm evolution, accommodating changing
environments, overlapping generations, and multivariate data", Ecology and Evolution 13(7) (2023),
e10194, Sections 2.4 and 2.5: the stacked model (7), the BLUP equation (8) and Theorems 2
and 3, equations (12) and (13), stated there for $p = 2$ traits and $q = 2$ environmental cues,
with $P_{yy} = R_t + Z_t G Z_t^\top$ (Appendix B) and diagonal non-additive covariances. Any
numbers of traits and parameters, any matrix $Z$ and any matrix $E$ are derived here. -/
theorem update_eq_selectionGradient {w : ι → ℝ} (hw : 𝔼 i, w i = 1) {Z : Matrix τ κ ℝ}
    {G E : Matrix κ κ ℝ} (hG : G.PosDef) (hR : (Z * E * Zᵀ).PosDef) (y : ι → τ → ℝ)
    (b : τ → ℝ) (x : ι → κ → ℝ)
    (hmme : IsMMESolution (Matrix.of fun (ji : τ × ι) (j : τ) => if ji.1 = j then (1 : ℝ) else 0)
      (Z ⊗ₖ (1 : Matrix ι ι ℝ)) (G ⊗ₖ (1 : Matrix ι ι ℝ)) ((Z * E * Zᵀ) ⊗ₖ (1 : Matrix ι ι ℝ))
      (fun ji => y ji.2 ji.1) b (fun ki => x ki.2 ki.1))
    (d : ι → κ → ℝ) (h7 : ∀ k, 𝔼 i, w i * (d i k - x i k) = 0) (k : κ) :
    (∑ i, w i * d i k) / ∑ i, w i - 𝔼 i, x i k =
      ((G * Zᵀ * (Z * (G + E) * Zᵀ)⁻¹) *ᵥ
        fun j => 𝔼 i, (w i - 𝔼 i', w i') * (y i j - 𝔼 i', y i' j)) k := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw
  rw [offspring_mean_sub_eq_cov hw (h7 k)]
  simp_rw [blup_apply hG hR y b x hmme _ k]
  rw [cov_sum_mul]
  simp [mulVec, dotProduct]

/-- **Without plasticity the dynamical BLUP update is the breeder's equation.** Let finitely
many unrelated individuals $i$ (additive relationship matrix $A = I_n$, with $n$ their number)
have relative fitnesses $w_i$ with mean $1$ and phenotype vectors $y_i \in \mathbb{R}^p$, for a
finite set of $p$ traits, without plasticity, so that the reaction-norm parameters are the $p$
intercepts. Let $G$ and $E$ be positive definite real $p \times p$ matrices (the additive genetic
and non-additive covariances of the intercepts). Let $\hat{\bar y}, \hat x_i \in \mathbb{R}^p$
solve Henderson's mixed-model equations for the stacked model $y = X \bar y + x + e$, with $y$
and $x$ stacked trait by trait, fixed-effect design $X = I_p \otimes 1_n$, random-effect
covariance $G \otimes I_n$ and residual covariance $E \otimes I_n$. Let
$\hat x^{\mathrm{desc}}_i \in \mathbb{R}^p$ (the means of the predictions over the descendants of
$i$), and suppose that for every trait $j$ the mean over the individuals of
$w_i (\hat x^{\mathrm{desc}}_{i,j} - \hat x_{i,j})$ is $0$ (Assumption 7). Then for every $j$,
$\sum_i w_i \hat x^{\mathrm{desc}}_{i,j} / \sum_i w_i - \frac{1}{n} \sum_i \hat x_{i,j} =
\big(G P_{aa}^{-1} \operatorname{cov}(w, y)\big)_j$ with $P_{aa} = G + E$, the multivariate
breeder's equation, where $\operatorname{cov}(w, y) \in \mathbb{R}^p$ has entries the means over
the individuals of $(w_i - \bar w)(y_{i,j'} - \bar y_{j'})$, with $\bar w$ and $\bar y_{j'}$ the
means of the fitnesses and of trait $j'$.

Source: R. Ergon, "Dynamical BLUP modeling of reaction norm evolution, accommodating changing
environments, overlapping generations, and multivariate data", Ecology and Evolution 13(7) (2023),
e10194, Section 2.6: the model (14) without plasticity and Theorem 4, stated there with a diagonal
matrix of non-additive variances. Any positive definite matrix $E$ is derived here. -/
theorem update_eq_breeder {w : ι → ℝ} (hw : 𝔼 i, w i = 1) {G E : Matrix τ τ ℝ} (hG : G.PosDef)
    (hE : E.PosDef) (y : ι → τ → ℝ) (b : τ → ℝ) (x : ι → τ → ℝ)
    (hmme : IsMMESolution (Matrix.of fun (ji : τ × ι) (j : τ) => if ji.1 = j then (1 : ℝ) else 0)
      (1 : Matrix (τ × ι) (τ × ι) ℝ) (G ⊗ₖ (1 : Matrix ι ι ℝ)) (E ⊗ₖ (1 : Matrix ι ι ℝ))
      (fun ji => y ji.2 ji.1) b (fun ki => x ki.2 ki.1))
    (d : ι → τ → ℝ) (h7 : ∀ j, 𝔼 i, w i * (d i j - x i j) = 0) (j : τ) :
    (∑ i, w i * d i j) / ∑ i, w i - 𝔼 i, x i j =
      ((G * (G + E)⁻¹) *ᵥ fun j' => 𝔼 i, (w i - 𝔼 i', w i') * (y i j' - 𝔼 i', y i' j')) j := by
  have hR : ((1 : Matrix τ τ ℝ) * E * (1 : Matrix τ τ ℝ)ᵀ).PosDef := by simpa using hE
  have hmme' : IsMMESolution
      (Matrix.of fun (ji : τ × ι) (j : τ) => if ji.1 = j then (1 : ℝ) else 0)
      ((1 : Matrix τ τ ℝ) ⊗ₖ (1 : Matrix ι ι ℝ)) (G ⊗ₖ (1 : Matrix ι ι ℝ))
      (((1 : Matrix τ τ ℝ) * E * (1 : Matrix τ τ ℝ)ᵀ) ⊗ₖ (1 : Matrix ι ι ℝ))
      (fun ji => y ji.2 ji.1) b (fun ki => x ki.2 ki.1) := by
    simpa [one_kronecker_one] using hmme
  simpa using update_eq_selectionGradient hw hG hR y b x hmme' d h7 j

section Population

open MeasureTheory ProbabilityTheory WithLp MetaMathlibExt

omit [Fintype κ] [DecidableEq κ] in
/-- Applying two matrices in turn on Euclidean space applies their product. -/
private theorem toEuclideanLin_comp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix κ τ ℝ) (B : Matrix τ σ ℝ) (v : EuclideanSpace ℝ σ) :
    toEuclideanLin A (toEuclideanLin B v) = toEuclideanLin (A * B) v := by
  ext k
  simp

/-- **Covariance of fitness with the reaction-norm parameters under selection on the traits.**
Let $Z$ be a real $p \times m$ matrix such that $v \mapsto v^\top Z$ is injective (full row rank),
for finite sets of $p$ traits and $m$ reaction-norm parameters, let $G$ and $E$ be positive
definite real $m \times m$ matrices, and let $P = G + E$ and $P_{yy} = Z P Z^\top$. On a
probability space let $a \sim \mathcal{N}(0, G)$ and $\epsilon \sim \mathcal{N}(0, E)$ be
independent random vectors in $\mathbb{R}^m$ (the additive and non-additive deviations of the
parameters), let $\bar\theta \in \mathbb{R}^m$, $\theta = \bar\theta + a + \epsilon$ and
$y = Z\theta$, and let $w = W(y)$ for a measurable $W : \mathbb{R}^p \to \mathbb{R}$ with
$\mathbb{E}[w^2] < \infty$ (fitness acting through the traits alone). Then
$\mathbb{E}[(w - \mathbb{E} w)(\theta - \bar\theta)] =
P Z^\top P_{yy}^{-1} \mathbb{E}[(w - \mathbb{E} w)(y - Z\bar\theta)]$, and
$G P^{-1} \mathbb{E}[(w - \mathbb{E} w)(\theta - \bar\theta)] =
G Z^\top P_{yy}^{-1} \mathbb{E}[(w - \mathbb{E} w)(y - Z\bar\theta)]$.

Source: R. Ergon, "Dynamical BLUP modeling of reaction norm evolution, accommodating changing
environments, overlapping generations, and multivariate data", Ecology and Evolution 13(7) (2023),
e10194, Section 2.3: the multivariate breeder's equation in parameter form (4) and its
selection-gradient form (5), stated there for one trait and one environmental cue, which the
source obtains from (4) by a linear transformation (citing Ergon 2022a) and says give identical
results only asymptotically, as the population size tends to infinity. The identities in
expectation, for any matrix $Z$ of full row rank, are derived here. -/
theorem cov_params_eq_of_selection_on_traits {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Matrix τ κ ℝ} {G E : Matrix κ κ ℝ}
    (hG : G.PosDef) (hE : E.PosDef) (hZ : Function.Injective Z.vecMul)
    {a e : Ω → EuclideanSpace ℝ κ} (ha : Measurable a) (he : Measurable e)
    (hind : IndepFun a e P) (hal : P.map a = multivariateGaussian 0 G)
    (hel : P.map e = multivariateGaussian 0 E) (θbar : EuclideanSpace ℝ κ)
    {θ : Ω → EuclideanSpace ℝ κ} (hθ : ∀ ω, θ ω = θbar + a ω + e ω)
    {y : Ω → EuclideanSpace ℝ τ} (hy : ∀ ω, y ω = toEuclideanLin Z (θ ω))
    {W : EuclideanSpace ℝ τ → ℝ} (hW : Measurable W) (hW2 : MemLp (fun ω => W (y ω)) 2 P) :
    (∫ ω, (W (y ω) - ∫ ω', W (y ω') ∂P) • (θ ω - θbar) ∂P) =
        toEuclideanLin ((G + E) * Zᵀ * (Z * (G + E) * Zᵀ)⁻¹)
          (∫ ω, (W (y ω) - ∫ ω', W (y ω') ∂P) • (y ω - toEuclideanLin Z θbar) ∂P) ∧
      toEuclideanLin (G * (G + E)⁻¹) (∫ ω, (W (y ω) - ∫ ω', W (y ω') ∂P) • (θ ω - θbar) ∂P) =
        toEuclideanLin (G * Zᵀ * (Z * (G + E) * Zᵀ)⁻¹)
          (∫ ω, (W (y ω) - ∫ ω', W (y ω') ∂P) • (y ω - toEuclideanLin Z θbar) ∂P) := by
  obtain rfl : θ = fun ω => θbar + a ω + e ω := funext hθ
  obtain rfl : y = fun ω => toEuclideanLin Z (θbar + a ω + e ω) := funext hy
  set c : ℝ := ∫ ω, W (toEuclideanLin Z (θbar + a ω + e ω)) ∂P with hc
  set f : Ω → ℝ := fun ω => W (toEuclideanLin Z (θbar + a ω + e ω)) - c with hf
  set V : Matrix τ τ ℝ := Z * (G + E) * Zᵀ with hVdef
  have hZG : (Z * G * Zᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same hZ
  have hZE : (Z * E * Zᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hE.mul_mul_conjTranspose_same hZ
  have hV1 : phenCov Z G (Z * E * Zᵀ) = V := by
    simp only [phenCov, hVdef, Matrix.mul_add, Matrix.add_mul]
  have hV2 : phenCov Z E (Z * G * Zᵀ) = V := by
    simp only [phenCov, hVdef, Matrix.mul_add, Matrix.add_mul]
    abel
  have hLm : Measurable (toEuclideanLin Z) := (continuous_toEuclideanLin Z).measurable
  have hZa : P.map (fun ω => toEuclideanLin Z (a ω)) = multivariateGaussian 0 (Z * G * Zᵀ) := by
    rw [show (fun ω => toEuclideanLin Z (a ω)) = toEuclideanLin Z ∘ a from rfl,
      ← Measure.map_map hLm ha, hal, map_toEuclideanLin_multivariateGaussian Z 0 hG.posSemidef,
      map_zero]
  have hZe : P.map (fun ω => toEuclideanLin Z (e ω)) = multivariateGaussian 0 (Z * E * Zᵀ) := by
    rw [show (fun ω => toEuclideanLin Z (e ω)) = toEuclideanLin Z ∘ e from rfl,
      ← Measure.map_map hLm he, hel, map_toEuclideanLin_multivariateGaussian Z 0 hE.posSemidef,
      map_zero]
  set y : Ω → EuclideanSpace ℝ τ := fun ω => toEuclideanLin Z (θbar + a ω + e ω) with hydef
  have hy1 : (fun ω => toEuclideanLin Z θbar + toEuclideanLin Z (a ω) + toEuclideanLin Z (e ω)) =
      y := by
    funext ω; simp [hydef, map_add]
  have hy2 : (fun ω => toEuclideanLin Z θbar + toEuclideanLin Z (e ω) + toEuclideanLin Z (a ω)) =
      y := by
    funext ω; simp only [hydef, map_add]; abel
  have hca := condExp_mixedModel ha (hLm.comp he) (hind.comp measurable_id hLm) hG hZE hal hZe
    Z Z θbar
  simp only [Function.comp_def] at hca
  rw [hy1, hV1] at hca
  have hce := condExp_mixedModel he (hLm.comp ha) (hind.symm.comp measurable_id hLm) hE hZG hel
    hZa Z Z θbar
  simp only [Function.comp_def] at hce
  rw [hy2, hV2] at hce
  have hym : Measurable y := hLm.comp ((measurable_const.add ha).add he)
  have hm : MeasurableSpace.comap y inferInstance ≤ mΩ := hym.comap_le
  have hfm : StronglyMeasurable[MeasurableSpace.comap y inferInstance] f :=
    ((hW.comp (comap_measurable y)).sub_const c).stronglyMeasurable
  have ha2 : MemLp a 2 P := by
    have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) G)
    rw [← hal, memLp_map_measure_iff aestronglyMeasurable_id ha.aemeasurable] at h
    exact h
  have he2 : MemLp e 2 P := by
    have h := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) E)
    rw [← hel, memLp_map_measure_iff aestronglyMeasurable_id he.aemeasurable] at h
    exact h
  have hae2 : MemLp (fun ω => a ω + e ω) 2 P := ha2.add he2
  have hf2 : MemLp f 2 P := hW2.sub (memLp_const c)
  have hfg : Integrable (fun ω => f ω • (a ω + e ω)) P :=
    memLp_one_iff_integrable.1 (hf2.smul hae2)
  set K : Matrix κ τ ℝ := (G + E) * Zᵀ * V⁻¹ with hKdef
  set L : EuclideanSpace ℝ τ →L[ℝ] EuclideanSpace ℝ κ :=
    LinearMap.toContinuousLinearMap (toEuclideanLin K) with hLdef
  have hcond : P[fun ω => a ω + e ω | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      fun ω => toEuclideanLin K (toEuclideanLin Z (a ω) + toEuclideanLin Z (e ω)) := by
    have hadd := condExp_add (ha2.integrable one_le_two) (he2.integrable one_le_two)
      (MeasurableSpace.comap y inferInstance)
    filter_upwards [hadd, hca, hce] with ω h1 h2 h3
    rw [show (fun ω => a ω + e ω) = a + e from rfl, h1, Pi.add_apply, h2, h3, hKdef]
    simp only [Matrix.add_mul, map_add, LinearMap.add_apply]
    abel
  have hLHS : (fun ω => (W (y ω) - c) • (θbar + a ω + e ω - θbar)) =
      fun ω => f ω • (a ω + e ω) := by
    funext ω
    simp only [hf, hydef]
    congr 1
    abel
  have hRHS : (fun ω => (W (y ω) - c) • (y ω - toEuclideanLin Z θbar)) =
      fun ω => f ω • (toEuclideanLin Z (a ω) + toEuclideanLin Z (e ω)) := by
    funext ω
    simp only [hf, hydef, map_add]
    congr 1
    abel
  have hint : Integrable (fun ω => f ω • (toEuclideanLin Z (a ω) + toEuclideanLin Z (e ω))) P := by
    have h := (LinearMap.toContinuousLinearMap (toEuclideanLin Z)).integrable_comp hfg
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp [map_add]
  have h1 : (∫ ω, (W (y ω) - c) • (θbar + a ω + e ω - θbar) ∂P) =
      toEuclideanLin K (∫ ω, (W (y ω) - c) • (y ω - toEuclideanLin Z θbar) ∂P) := by
    rw [hLHS, hRHS]
    calc ∫ ω, f ω • (a ω + e ω) ∂P
        = ∫ ω, (P[fun ω => f ω • (a ω + e ω) | MeasurableSpace.comap y inferInstance]) ω ∂P :=
          (integral_condExp hm).symm
      _ = ∫ ω, f ω • (P[fun ω => a ω + e ω | MeasurableSpace.comap y inferInstance]) ω ∂P :=
          integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left
            hfm.aestronglyMeasurable hfg (hae2.integrable one_le_two))
      _ = ∫ ω, L (f ω • (toEuclideanLin Z (a ω) + toEuclideanLin Z (e ω))) ∂P := by
          refine integral_congr_ae (hcond.mono fun ω h => ?_)
          simp only [h, hLdef, LinearMap.coe_toContinuousLinearMap', map_smul]
      _ = L (∫ ω, f ω • (toEuclideanLin Z (a ω) + toEuclideanLin Z (e ω)) ∂P) :=
          L.integral_comp_comm hint
      _ = _ := by simp [hLdef]
  refine ⟨h1, ?_⟩
  rw [h1, toEuclideanLin_comp]
  have hP : IsUnit (G + E).det := isUnit_iff_ne_zero.mpr (hG.add hE).det_pos.ne'
  congr 2
  rw [hKdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, nonsing_inv_mul _ hP,
    Matrix.mul_one]

end Population

end Domains.Biology.StatisticalGenetics.DynamicalBLUP
