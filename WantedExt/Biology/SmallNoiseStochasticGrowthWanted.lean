/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.Leslie
public import WantedExt.Biology.Ecology.EigenvalueSensitivityWanted
import all WantedExt.Biology.Ecology.EigenvalueSensitivityWanted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.SmallNoiseStochasticGrowthWanted

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Ecology.Leslie
open WantedExt.Biology.Ecology.EigenvalueSensitivityWanted

/-- Covariance tensor of a random `n × n` real matrix `A` with probability law `μ`: row `(i,k)`
and column `(j,l)` equal to `Cov(Aᵢⱼ,Aₖₗ)`. This is the expected Kronecker square of the
centered matrix. -/
noncomputable def covarianceTensor {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Ω → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  fun p q => covariance (fun ω => A ω p.1 q.1) (fun ω => A ω p.2 q.2) μ

/-- For a random `n × n` real matrix `A` with law `μ`, a number `λ` and vectors `w`, `v`, the
approximate growth rate is `log λ − Σ_{i,j,k,l} v_i w_j v_k w_l Cov(A_ij, A_kl) / (2λ²(v·w)²)`,
that is `log λ − (v⊗v)ᵀ C (w⊗w) / (2λ²(v·w)²)` with `C` the covariance tensor. Price and Jones
(2020), Eq. (12), give it for `λ`, `w` and `v` the dominant eigenvalue and the right and left
eigenvectors of the mean matrix, without the serial autocorrelation term of Tuljapurkar's
approximation. It is a defined approximation, not the exact growth limit. -/
noncomputable def approximateGrowthRate {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (w v : Fin n → ℝ) : ℝ :=
  Real.log lam -
    ((fun p : Fin n × Fin n => v p.1 * v p.2) ⬝ᵥ
      (covarianceTensor μ A *ᵥ (fun q => w q.1 * w q.2))) /
      (2 * lam ^ 2 * (v ⬝ᵥ w) ^ 2)

/-- The single-entry approximation `log λ − d² s / (2λ²)`. Price and Jones (2020), Eq. (13), give
it with `λ` the dominant eigenvalue of the mean matrix, `d = ∂λ/∂A_ij` and `s` the variance of
`A_ij`. -/
noncomputable def singleEntryApproximation (lam d s : ℝ) : ℝ :=
  Real.log lam - d ^ 2 * s / (2 * lam ^ 2)

/-- **Small-noise stochastic growth and the variance penalty.** For a nonempty finite
age-structured population and a probability measure `μ`, let `A` be a random nonnegative Leslie
matrix with survival probabilities in `[0,1]`, and let its fixed mean `mean` be irreducible and
primitive, with positive Perron root `lam`, stable age vector `w`, and reproductive values `v`.
Entrywise finite second moments supply the measurability and integrability needed for covariance and
variance. Simplicity is stated explicitly to use Caswell's sensitivity prerequisite.

The covariance tensor is the expected Kronecker square of `A - mean`; its contraction is
the expected square of `vᵀ(A - mean)w`. Hence the defined small-noise approximation is
`log lam` minus a nonnegative correction. If only entry `(i,j)` varies, its correction is
`d² Var(Aᵢⱼ)/(2 lam²)`, where `d` is the entry derivative of the eigenvalue branch supplied
by Caswell's formula. Under `vᵀw = 1`, `d = vᵢwⱼ`. For nonzero sensitivity, the correction
vanishes exactly at zero variance, equivalently when that entry equals its mean almost
surely, and approximate fitness strictly decreases with variance at fixed mean.

Price and Jones apply this formula to serially independent environments with small fluctuations. The
recorded identities concern the one-step law and the defined approximation; they do not quantify how
close it is to exact fitness. Their source gives neither an error order nor a quantitative smallness
condition. The exact stochastic growth rate is the limit of normalized log population size; under
weak ergodicity it does not depend on the nonnegative nonzero initial vector (background, not stated
here). Exact fitness can depend on the whole distribution, so the variance ordering below is
asserted only for the approximation.

Sources: M. H. Price and J. H. Jones, "Fitness-maximizers employ pessimistic probability
weighting for decisions under risk", Evolutionary Human Sciences 2 (2020), e28, §5,
Eqs. (6)–(13), the sensitivity formula after Eq. (13), and Table 1,
https://doi.org/10.1017/ehs.2020.28; S. D. Tuljapurkar, "Population dynamics in variable
environments. III. Evolutionary dynamics of r-selection", Theoretical Population Biology
21 (1982), 141–165, https://doi.org/10.1016/0040-5809(82)90010-7. -/
public theorem_wanted small_noise_growth_variance_penalty
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hLeslie : ∀ᵐ ω ∂μ, ∃ F P : Fin n → ℝ,
      (∀ j, 0 ≤ F j) ∧ (∀ j, P j ∈ Set.Icc (0 : ℝ) 1) ∧ A ω = leslieMatrix F P)
    (hsecond : ∀ i j, MemLp (fun ω => A ω i j) 2 μ)
    (mean : Matrix (Fin n) (Fin n) ℝ)
    (hmean : ∀ i j, mean i j = ∫ ω, A ω i j ∂μ)
    (hirr : mean.IsIrreducible)
    (hprim : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (mean ^ k) i j)
    (lam : ℝ) (hlam : 0 < lam) (hsimple : IsSimpleEigenvalue mean lam)
    (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hAw : mean *ᵥ w = lam • w) (hvA : v ᵥ* mean = lam • v) :
    let Λ := Classical.choose
      (❰eigenvalue_sensitivity❱ mean lam hsimple w v
        (by intro h; exact (hw 0).ne' (congrFun h 0))
        (by intro h; exact (hv 0).ne' (congrFun h 0)) hAw hvA).2
    covarianceTensor μ A =
      (fun p q => ∫ ω, kronecker (A ω - mean) (A ω - mean) p q ∂μ) ∧
    ((fun p : Fin n × Fin n => v p.1 * v p.2) ⬝ᵥ
      (covarianceTensor μ A *ᵥ (fun q => w q.1 * w q.2))) =
      (∫ ω, (v ⬝ᵥ ((A ω - mean) *ᵥ w)) ^ 2 ∂μ) ∧
    approximateGrowthRate μ A lam w v = Real.log lam -
      (∫ ω, (v ⬝ᵥ ((A ω - mean) *ᵥ w)) ^ 2 ∂μ) /
        (2 * lam ^ 2 * (v ⬝ᵥ w) ^ 2) ∧
    approximateGrowthRate μ A lam w v ≤ Real.log lam ∧
    ∀ i j : Fin n,
      let d := fderiv ℝ Λ mean (Pi.single i (Pi.single j (1 : ℝ)))
      d = v i * w j / (v ⬝ᵥ w) ∧
      (v ⬝ᵥ w = 1 → d = v i * w j) ∧
      ((∀ k l : Fin n, (k, l) ≠ (i, j) →
          (fun ω => A ω k l) =ᵐ[μ] (fun _ => mean k l)) →
        approximateGrowthRate μ A lam w v =
          singleEntryApproximation lam d (variance (fun ω => A ω i j) μ) ∧
        (d ≠ 0 →
          (approximateGrowthRate μ A lam w v = Real.log lam ↔
            variance (fun ω => A ω i j) μ = 0)) ∧
        (variance (fun ω => A ω i j) μ = 0 ↔
          (fun ω => A ω i j) =ᵐ[μ] (fun _ => mean i j))) ∧
      (d ≠ 0 →
        (∀ s : ℝ, 0 ≤ s → singleEntryApproximation lam d s ≤ Real.log lam ∧
          (singleEntryApproximation lam d s = Real.log lam ↔ s = 0)) ∧
        StrictAntiOn (singleEntryApproximation lam d) (Set.Ici (0 : ℝ)))

end WantedExt.Biology.SmallNoiseStochasticGrowthWanted
