/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.StratifiedLDScore
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted

open MeasureTheory
open MathlibExt.Biology.StatisticalGenetics

/-- The population standard deviation of annotation `c` over the heritability SNP set `S`:
the square root of the mean squared deviation from its finite mean. -/
noncomputable def annotationSD {M : ℕ} {ι : Type*} (S : Finset (Fin M))
    (a : Fin M → ι → ℝ) (c : ι) : ℝ :=
  Real.sqrt (S.expect fun j => (a j c - S.expect (fun k => a k c)) ^ 2)

/-- The change in linear per-SNP heritability when annotation `c` increases from zero by
one standard deviation, with the other annotations fixed at zero, divided by the mean
model-implied per-SNP heritability over `S`. -/
noncomputable def standardizedEffect {M : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (Fin M)) (a : Fin M → ι → ℝ) (τ : ι → ℝ) (c : ι) : ℝ :=
  (dotProduct τ (Function.update (fun _ => 0) c (annotationSD S a c)) -
    dotProduct τ (fun _ => 0)) / S.expect (fun j => dotProduct τ (a j))

/-- **Stratified LD-score regression with a confounding term** (Gazal et al. 2017, Eq. (1)): if the
per-SNP effect variances are linear in the annotations, `σ²_j = ∑_c τ_c a_{jc}` for every SNP `j`,
the genotype matrix is standardized, `N ≠ 0`, and the noise variance is written `σ²_e = N b + 1`,
then for every SNP `j`, `𝔼[χ²_j] = N ∑_c τ_c ℓ(j, c) + N b + 1`, where
`ℓ(j, c) = ∑_k a_{kc} r_{jk}²` is the annotation LD score. -/
theorem integral_chiSq_of_confounding {N M : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} (D : StratifiedLDScore.Model μ N M)
    (a : Fin M → ι → ℝ) (τ : ι → ℝ)
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (X : Matrix (Fin N) (Fin M) ℝ) (hN : N ≠ 0) (hX : LDScore.IsStandardized X)
    (b : ℝ) (hb : D.sigmaE2 = N * b + 1) (j : Fin M) :
    ∫ ω, D.chiSq X j ω ∂μ =
      N * ∑ c, τ c * StratifiedLDScore.annotLDScore X a j c + N * b + 1 := by
  rw [D.integral_chiSq_of_annot X a τ hσ hN j hX, hb]
  ring

/-- **Standardized annotation effect size in stratified LD-score regression**: if the per-SNP effect
variances are linear in the annotations, `σ²_j = ∑_c τ_c a_{jc}` for every SNP `j`, then
`τ*_c = M_h² sd_c τ_c / h_g²`, where the SNP count, total heritability and population standard
deviation all use the same SNP set `S`. This is the one-standard-deviation change in the linear
per-SNP heritability, holding other annotations fixed, divided by mean per-SNP heritability. It is
invariant under positive annotation rescaling with inverse coefficient rescaling, annotation shifts
with a compensating all-ones base coefficient, and nonzero trait rescaling. For every SNP set `C`,
`∑_{j ∈ C} σ²_j = ∑_{j ∈ C} ∑_c a_{jc} τ_c`.

Under a probability measure with mean-zero effects, `Var(β_j) = ∑_c a_{jc} τ_c` for every SNP `j`.
Nonzero total heritability makes the normalization meaningful and implies `S` is nonempty. A
constant annotation is allowed. The shift clause uses a base annotation distinct from the annotation
being shifted. For a standardized genotype matrix with `N ≠ 0` and residual variance
`σ²_e = N b + 1`, `𝔼[χ²_j] = N ∑_c τ_c ℓ(j, c) + N b + 1` for every SNP `j`.

Source: S. Gazal, H. K. Finucane, N. A. Furlotte et al., "Linkage disequilibrium-dependent
architecture of human complex traits shows action of negative selection", Nature Genetics
49 (2017), 1421–1427, https://doi.org/10.1038/ng.3954, equations (1) and (6)–(8) and the
Online Methods quintile-heritability formula (preprint numbering). -/
public theorem_wanted standardizedEffect_spec {N M : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (D : StratifiedLDScore.Model μ N M)
    (a : Fin M → ι → ℝ) (τ : ι → ℝ) (S : Finset (Fin M))
    (hσ : ∀ j, D.sigma2 j = ∑ c, τ c * a j c)
    (hcentered : ∀ j, ∫ ω, D.beta j ω ∂μ = 0)
    (hh : ∑ j ∈ S, D.sigma2 j ≠ 0) :
    (∀ j, ProbabilityTheory.variance (D.beta j) μ = ∑ c, a j c * τ c) ∧
    (∀ (X : Matrix (Fin N) (Fin M) ℝ), N ≠ 0 → LDScore.IsStandardized X →
      ∀ b : ℝ, D.sigmaE2 = N * b + 1 → ∀ j,
        ∫ ω, D.chiSq X j ω ∂μ =
          N * ∑ c, τ c * StratifiedLDScore.annotLDScore X a j c + N * b + 1) ∧
    (∑ j ∈ S, D.sigma2 j) = ∑ j ∈ S, ∑ c, a j c * τ c ∧
    (∀ c, standardizedEffect S a τ c =
      ((S.card : ℝ) * annotationSD S a c / (∑ j ∈ S, D.sigma2 j)) * τ c) ∧
    (∀ c (x : ι → ℝ),
      (dotProduct τ (Function.update x c (x c + annotationSD S a c)) -
        dotProduct τ x) / ((∑ j ∈ S, D.sigma2 j) / (S.card : ℝ)) =
          standardizedEffect S a τ c) ∧
    (∀ c (α : ℝ), 0 < α →
      let a' := fun j => Function.update (a j) c (α * a j c)
      let τ' := Function.update τ c (τ c / α)
      (∀ j, dotProduct τ' (a' j) = D.sigma2 j) ∧
        ∀ d, standardizedEffect S a' τ' d = standardizedEffect S a τ d) ∧
    (∀ c base, c ≠ base → (∀ j, a j base = 1) → ∀ β : ℝ,
      let a' := fun j => Function.update (a j) c (a j c + β)
      let τ' := Function.update τ base (τ base - β * τ c)
      (∀ j, dotProduct τ' (a' j) = D.sigma2 j) ∧
        ∀ d, standardizedEffect S a' τ' d = standardizedEffect S a τ d) ∧
    (∀ t : ℝ, t ≠ 0 →
      let τ' := fun c => t ^ 2 * τ c
      (∀ j, dotProduct τ' (a j) = t ^ 2 * D.sigma2 j) ∧
        ∀ c, standardizedEffect S a τ' c = standardizedEffect S a τ c) ∧
    (∀ C : Finset (Fin M),
      (∑ j ∈ C, D.sigma2 j) = ∑ j ∈ C, ∑ c, a j c * τ c)

end WantedExt.Biology.StatisticalGenetics.StratifiedLDScoreStandardizedEffectWanted
