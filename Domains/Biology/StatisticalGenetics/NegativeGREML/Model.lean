/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extended signed GREML in the eigenbasis of the relationship matrix -/

open Set
open MathlibExt.Biology.StatisticalGenetics.GREMLREML (contrastVar spectralLogLik)

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.NegativeGREML

variable {ι : Type*} [Fintype ι]

/-- Empirical mean over eigen-directions. Probability and likelihood applications have
nonempty index sets; totalized division at an empty set is not a statistical mean.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and the following paragraph](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def mean (u : ι → ℝ) : ℝ := (∑ i, u i) / Fintype.card ι

/-- Empirical covariance with divisor `n`, written as mean product minus product of means.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, following equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def covariance (u v : ι → ℝ) : ℝ :=
  mean (fun i => u i * v i) - mean u * mean v

/-- Relative variance in eigen-direction `i`: one plus the heritability parameter times
its eigenvalue deviation from one. `d` stores the eigenvalue `sᵢ²`, not `sᵢ`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (2)–(4) and Appendix A](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
def shape (d : ι → ℝ) (ψ : ℝ) (i : ι) : ℝ := 1 + ψ * (d i - 1)

/-- Convert `(s, ψ)`, total variance and signed heritability, to
`(genetic component, residual component)`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (1)–(2)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
def components (s ψ : ℝ) : ℝ × ℝ := (s * ψ, s * (1 - ψ))

/-- The signed covariance family in Appendix A: positive total scale, positive variance
in each direction, and `ψ ≤ 1`. Negative `ψ` is allowed. At `ψ=1` the residual component
is zero, so the family includes this endpoint only for a strictly positive spectrum.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (2) and Appendix A around (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
def Admissible (d : ι → ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.2 ≤ 1 ∧ ∀ i, 0 < shape d p.2 i

omit [Fintype ι] in
/-- In the rotated coordinates, the variance is total scale times the relative variance.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (2) and its spectral form](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This is the variance-component projection after the total-scale change of variables. -/
theorem contrastVar_components (d : ι → ℝ) (s ψ : ℝ) (i : ι) :
    contrastVar d (components s ψ) i = s * shape d ψ i := by
  unfold contrastVar components shape
  ring

omit [Fintype ι] in
/-- With a finite positive noise precision and away from `ψ=1`, the source's precision
formula agrees with the total-variance formula. No such division is used at `ψ=1`.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (2)–(3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

The equality follows by clearing the precision and residual-share denominators. -/
theorem precision_variance (d : ι → ℝ) (θ ψ : ℝ) (hθ : θ ≠ 0) (hψ : ψ ≠ 1) (i : ι) :
    θ⁻¹ * (1 + (ψ / (1 - ψ)) * d i) = (θ * (1 - ψ))⁻¹ * shape d ψ i := by
  have hn : 1 - ψ ≠ 0 := sub_ne_zero.mpr hψ.symm
  unfold shape
  field_simp
  ring

/-- The whole spectral Gaussian log-likelihood in total-variance and heritability
coordinates. With no fixed effects this is the likelihood in Proposition 1. The same
expression applies to already selected orthonormal error contrasts in REML.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equations (2)–(4) and Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def logLikelihood (d z : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  spectralLogLik d z (components p.1 p.2)

/-- A maximum of the signed Gaussian likelihood over the paper's admissible family.
This definition neither truncates negative values nor makes `ψ=0` automatically critical.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Proposition 1 and Appendix A](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
def IsFit (d z : ι → ℝ) (p : ℝ × ℝ) : Prop :=
  Admissible d p ∧ IsMaxOn (logLikelihood d z) {q | Admissible d q} p

omit [Fintype ι] in
/-- At the zero-residual boundary, feasibility is exactly positivity of every eigenvalue
and of total scale. In particular, a zero eigenvalue excludes this boundary.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (2) and Appendix A](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This is derived by evaluating the variance at `ψ=1`. -/
theorem admissible_one_iff (d : ι → ℝ) (s : ℝ) :
    Admissible d (s, 1) ↔ 0 < s ∧ ∀ i, 0 < d i := by
  simp [Admissible, shape]

/-- When all eigenvalues equal one, the likelihood is independent of heritability at
fixed total scale. Near-identity alone is not a negative-estimation assumption.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (2) and spectral spread condition (10)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/).

This finite failure of identifiability is derived by substituting the constant spectrum. -/
theorem logLikelihood_identity (z : ι → ℝ) (s ψ φ : ℝ) :
    logLikelihood (fun _ => 1) z (s, ψ) = logLikelihood (fun _ => 1) z (s, φ) := by
  simp [logLikelihood, spectralLogLik, contrastVar_components, shape]

/-- Squared rotated phenotype divided by the relative variance, with no `(1-ψ)` factor.
This convention stays regular at `ψ=1` when all eigenvalues are positive.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and Appendix A, (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def weightedSquare (d z : ι → ℝ) (ψ : ℝ) (i : ι) : ℝ := z i ^ 2 / shape d ψ i

/-- The scale estimate at fixed heritability, the mean of the normalized squared coordinates.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def profileScale (d z : ι → ℝ) (ψ : ℝ) : ℝ := mean (weightedSquare d z ψ)

/-- The derivative of the logarithm of relative variance in each eigen-direction.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, Appendix A around (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def slopeWeight (d : ι → ℝ) (ψ : ℝ) (i : ι) : ℝ := (d i - 1) / shape d ψ i

/-- The uncancelled profile score covariance. It keeps the actual score at `ψ=0`,
where the covariance using the paper's unconverted `wᵢ=(1-ψ)/shapeᵢ` is identically zero.

Source: Steinsaltz, Dahl and Wachter, [PMC7268991, equation (4) and Appendix A, (A1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7268991/). -/
noncomputable def scoreCov (d z : ι → ℝ) (ψ : ℝ) : ℝ :=
  covariance (weightedSquare d z ψ) (slopeWeight d ψ)

end Domains.Biology.StatisticalGenetics.NegativeGREML
