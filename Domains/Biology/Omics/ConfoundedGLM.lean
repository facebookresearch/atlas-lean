/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ConfoundedGLMIdentification
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Direct effects in a confounded exponential-family GLM

The expression `y ∈ ℝ^p` of `p` genes has conditionally independent entries from a regular
one-parameter exponential family with natural parameters `θ = B x + Γ z`, where `x ∈ ℝ^d` are
observed covariates with direct effects `B ∈ ℝ^(p×d)` and `z ∈ ℝ^r` unmeasured confounders with
loadings `Γ ∈ ℝ^(p×r)`. With the projection coefficient `D = E[z xᵀ] E[x xᵀ]⁻¹` and the latent
component `w = z - D x`, `θ = (B + Γ D) x + Γ w`: regression on `x` alone recovers the confounded
coefficient `B + Γ D`, while projecting out the column space of `Γ` removes the confounders
exactly. This file proves these population identities and the asymptotic identification of `B`
from the second moments of `(x, θ)`.

## Main definitions

* `naturalParam`: `θ = B x + Γ z`.
* `projCoef`, `latentResidual`: `D = E[z xᵀ] E[x xᵀ]⁻¹` and `w = z - D x`.
* `secondMoment`: the second-moment matrix `E[u vᵀ]` of two random vectors.

## Main results

* `naturalParam_eq_confounded`: `θ = (B + Γ D) x + Γ w`, equation (2.1).
* `orthProj_naturalParam`: `P_Γ^⊥ θ = P_Γ^⊥ B x`.
* `secondMoment_latentResidual`, `regressionCoef_naturalParam`, `orthProj_regressionCoef`:
  `E[w xᵀ] = 0`, `E[θ xᵀ] E[x xᵀ]⁻¹ = B + Γ D` and `P_Γ^⊥ E[θ xᵀ] E[x xᵀ]⁻¹ = P_Γ^⊥ B`.
* `secondMoment_latentComponent`: `E[(Γ w) (Γ w)ᵀ] = Γ E[w wᵀ] Γᵀ`.
* `directEffect_asymptotically_identified`: two models with the same residual covariance and the
  same confounded coefficient that satisfy Proposition 1 have the same `P_Γ` eventually and
  direct effects that agree in the limit.

## Implementation notes

Vectors are functions `Fin k → ℝ`, `P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` is `Matrix.colSpaceProj`, and Mathlib's
inverse of a singular matrix is `0`; the statements that need an inverse assume invertibility.
Expectations are Bochner integrals with respect to an arbitrary measure, with integrability
assumed where linearity is used. The regular exponential family itself is
`MathlibExt.Probability.RegularExpFamily`.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Section 2.1 and Appendix A.
-/

@[expose] public section

namespace Domains.Biology.Omics.ConfoundedGLM

open Matrix MeasureTheory Filter Asymptotics Finset Topology

/-! ### The population model -/

section Population

variable {p d r : ℕ}

/-- **Natural parameters of the confounded exponential-family GLM.** For `p` genes, `d` observed
covariates and `r` unmeasured confounders, the natural parameters of the expression vector are
`θ = B x + Γ z ∈ ℝ^p`, with direct effects `B ∈ ℝ^(p×d)` of the covariates `x ∈ ℝ^d` and loadings
`Γ ∈ ℝ^(p×r)` of the confounders `z ∈ ℝ^r`. Given `θ`, the expression of gene `j` follows a regular
one-parameter exponential family with natural parameter `θ_j`
(`MathlibExt.Probability.RegularExpFamily`), independently across genes.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
def naturalParam (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ)
    (x : Fin d → ℝ) (z : Fin r → ℝ) : Fin p → ℝ :=
  B *ᵥ x + Γ *ᵥ z

/-- **Projection coefficient of the confounders on the covariates.** `D = S_zx S_xx⁻¹ ∈ ℝ^(r×d)` for
the second-moment matrices `S_zx = E[z xᵀ]` and `S_xx = E[x xᵀ]`, so that `D x` is the best linear
predictor of `z` from `x` (`secondMoment_latentResidual`). When `S_xx` is singular, Mathlib's
inverse is `0`, and so is `D`; the results that use `D` assume `S_xx` invertible.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
noncomputable def projCoef (Szx : Matrix (Fin r) (Fin d) ℝ) (Sxx : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin r) (Fin d) ℝ :=
  Szx * Sxx⁻¹

/-- **Uncorrelated latent component.** `w = z - D x`, the part of the confounders `z` that the
covariates `x` do not predict linearly. For the projection coefficient `D = E[z xᵀ] E[x xᵀ]⁻¹` it
is uncorrelated with `x` (`secondMoment_latentResidual`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
def latentResidual (D : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) (z : Fin r → ℝ) : Fin r → ℝ :=
  z - D *ᵥ x

/-- **Confounded decomposition of the natural parameters.** For every `D ∈ ℝ^(r×d)`,
`θ = B x + Γ z = (B + Γ D) x + Γ w` with `w = z - D x`. With `D` the projection coefficient,
regressing `θ` on `x` alone therefore gives the confounded coefficient `B + Γ D`, not the direct
effect `B` (`regressionCoef_naturalParam`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1, equation (2.1). -/
theorem naturalParam_eq_confounded (B : Matrix (Fin p) (Fin d) ℝ) (Γ : Matrix (Fin p) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin d) ℝ) (x : Fin d → ℝ) (z : Fin r → ℝ) :
    naturalParam B Γ x z = (B + Γ * D) *ᵥ x + Γ *ᵥ latentResidual D x z := by
  simp only [naturalParam, latentResidual, add_mulVec, mulVec_sub, ← mulVec_mulVec]
  abel

/-- **Exact confounder elimination.** If `Γᵀ Γ` is invertible (`Γ` has full column rank), the
projection `P_Γ^⊥ = I - P_Γ` onto the orthogonal complement of the column space of `Γ`, with
`P_Γ = Γ (Γᵀ Γ)⁻¹ Γᵀ` (`Matrix.colSpaceProj`), removes the confounders exactly:
`P_Γ^⊥ θ = P_Γ^⊥ B x` for all `x` and `z`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem orthProj_naturalParam {Γ : Matrix (Fin p) (Fin r) ℝ} (hΓ : IsUnit (Γᵀ * Γ).det)
    (B : Matrix (Fin p) (Fin d) ℝ) (x : Fin d → ℝ) (z : Fin r → ℝ) :
    (1 - colSpaceProj Γ) *ᵥ naturalParam B Γ x z = (1 - colSpaceProj Γ) *ᵥ (B *ᵥ x) := by
  have h0 : (1 - colSpaceProj Γ) * Γ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, colSpaceProj_mul_cancel hΓ, sub_self]
  rw [naturalParam, mulVec_add, mulVec_mulVec z, h0, zero_mulVec, add_zero]

end Population

/-! ### Population second moments -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]

/-- **Second-moment matrix.** For random vectors `u : Ω → ℝ^a` and `v : Ω → ℝ^b` on a measure space
`(Ω, μ)`, `E[u vᵀ]` is the `a × b` matrix with entries `∫ u_i v_j dμ` (Bochner integrals, so an
entry that is not integrable is `0`). For mean-zero vectors it is the cross-covariance matrix, and
`secondMoment μ w w` is the covariance `Σ_w` of a mean-zero `w`. -/
noncomputable def secondMoment (μ : Measure Ω) (u : Ω → a → ℝ) (v : Ω → b → ℝ) : Matrix a b ℝ :=
  of fun i j => ∫ ω, u ω i * v ω j ∂μ

omit [Fintype a] [Fintype b] in
theorem secondMoment_transpose (μ : Measure Ω) (u : Ω → a → ℝ) (v : Ω → b → ℝ) :
    (secondMoment μ u v)ᵀ = secondMoment μ v u := by
  ext i j
  simp [secondMoment, mul_comm]

omit [Fintype b] [Fintype c] in
theorem secondMoment_mulVec_left (μ : Measure Ω) (M : Matrix c a ℝ) (u : Ω → a → ℝ)
    (v : Ω → b → ℝ) (h : ∀ i j, Integrable (fun ω => u ω i * v ω j) μ) :
    secondMoment μ (fun ω => M *ᵥ u ω) v = M * secondMoment μ u v := by
  ext k j
  simp only [secondMoment, of_apply, Matrix.mul_apply, mulVec, dotProduct, sum_mul]
  rw [integral_finsetSum _ fun i _ => ((h i j).const_mul (M k i)).congr
    (Eventually.of_forall fun ω => by simp only [mul_assoc])]
  refine sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  simp only [mul_assoc]

omit [Fintype a] [Fintype b] in
theorem secondMoment_add_left (μ : Measure Ω) (u u' : Ω → a → ℝ) (v : Ω → b → ℝ)
    (h : ∀ i j, Integrable (fun ω => u ω i * v ω j) μ)
    (h' : ∀ i j, Integrable (fun ω => u' ω i * v ω j) μ) :
    secondMoment μ (fun ω => u ω + u' ω) v = secondMoment μ u v + secondMoment μ u' v := by
  ext i j
  simp only [secondMoment, of_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  exact integral_add (h i j) (h' i j)

omit [Fintype a] [Fintype b] in
theorem secondMoment_sub_left (μ : Measure Ω) (u u' : Ω → a → ℝ) (v : Ω → b → ℝ)
    (h : ∀ i j, Integrable (fun ω => u ω i * v ω j) μ)
    (h' : ∀ i j, Integrable (fun ω => u' ω i * v ω j) μ) :
    secondMoment μ (fun ω => u ω - u' ω) v = secondMoment μ u v - secondMoment μ u' v := by
  ext i j
  simp only [secondMoment, of_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (h i j) (h' i j)

omit [Fintype b] [Fintype c] in
private theorem integrable_mulVec_mul (μ : Measure Ω) (M : Matrix c a ℝ) (u : Ω → a → ℝ)
    (v : Ω → b → ℝ) (h : ∀ i j, Integrable (fun ω => u ω i * v ω j) μ) (k : c) (j : b) :
    Integrable (fun ω => (M *ᵥ u ω) k * v ω j) μ := by
  simp only [mulVec, dotProduct, sum_mul]
  exact integrable_finsetSum _ fun i _ => ((h i j).const_mul (M k i)).congr
    (Eventually.of_forall fun ω => by simp only [mul_assoc])

variable {p d r : ℕ}

/-- **Second moments of the natural parameters.** If the entries of `x xᵀ` and of `z xᵀ` are
integrable, then `θ = B x + Γ z` has `E[θ xᵀ] = B E[x xᵀ] + Γ E[z xᵀ]`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem secondMoment_naturalParam (μ : Measure Ω) (B : Matrix (Fin p) (Fin d) ℝ)
    (Γ : Matrix (Fin p) (Fin r) ℝ) (x : Ω → Fin d → ℝ) (z : Ω → Fin r → ℝ)
    (hxx : ∀ i j, Integrable (fun ω => x ω i * x ω j) μ)
    (hzx : ∀ i j, Integrable (fun ω => z ω i * x ω j) μ) :
    secondMoment μ (fun ω => naturalParam B Γ (x ω) (z ω)) x =
      B * secondMoment μ x x + Γ * secondMoment μ z x := by
  simp only [naturalParam]
  rw [secondMoment_add_left μ _ _ x (integrable_mulVec_mul μ B x x hxx)
    (integrable_mulVec_mul μ Γ z x hzx), secondMoment_mulVec_left μ B x x hxx,
    secondMoment_mulVec_left μ Γ z x hzx]

/-- **The latent component is uncorrelated with the covariates.** If the entries of `x xᵀ` and of
`z xᵀ` are integrable and `E[x xᵀ]` is invertible, then `w = z - D x` with the projection
coefficient `D = E[z xᵀ] E[x xᵀ]⁻¹` satisfies `E[w xᵀ] = 0`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem secondMoment_latentResidual (μ : Measure Ω) (x : Ω → Fin d → ℝ) (z : Ω → Fin r → ℝ)
    (hxx : ∀ i j, Integrable (fun ω => x ω i * x ω j) μ)
    (hzx : ∀ i j, Integrable (fun ω => z ω i * x ω j) μ)
    (hS : IsUnit (secondMoment μ x x).det) :
    secondMoment μ
        (fun ω => latentResidual (projCoef (secondMoment μ z x) (secondMoment μ x x)) (x ω) (z ω))
        x = 0 := by
  simp only [latentResidual]
  rw [secondMoment_sub_left μ _ _ x hzx (integrable_mulVec_mul μ _ x x hxx),
    secondMoment_mulVec_left μ _ x x hxx, projCoef, Matrix.mul_assoc, nonsing_inv_mul _ hS,
    Matrix.mul_one, sub_self]

/-- **Regression on the covariates alone gives the confounded coefficient.** If the entries of
`x xᵀ` and of `z xᵀ` are integrable and `E[x xᵀ]` is invertible, the population regression
coefficient of `θ = B x + Γ z` on `x` is `E[θ xᵀ] E[x xᵀ]⁻¹ = B + Γ D` with
`D = E[z xᵀ] E[x xᵀ]⁻¹`: the confounded coefficient, which differs from the direct effect `B`
unless `Γ D = 0`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem regressionCoef_naturalParam (μ : Measure Ω) (B : Matrix (Fin p) (Fin d) ℝ)
    (Γ : Matrix (Fin p) (Fin r) ℝ) (x : Ω → Fin d → ℝ) (z : Ω → Fin r → ℝ)
    (hxx : ∀ i j, Integrable (fun ω => x ω i * x ω j) μ)
    (hzx : ∀ i j, Integrable (fun ω => z ω i * x ω j) μ)
    (hS : IsUnit (secondMoment μ x x).det) :
    secondMoment μ (fun ω => naturalParam B Γ (x ω) (z ω)) x * (secondMoment μ x x)⁻¹ =
      B + Γ * projCoef (secondMoment μ z x) (secondMoment μ x x) := by
  rw [secondMoment_naturalParam μ B Γ x z hxx hzx, Matrix.add_mul, Matrix.mul_assoc,
    mul_nonsing_inv _ hS, Matrix.mul_one, projCoef, Matrix.mul_assoc]

/-- **The projected regression coefficient is the projected direct effect.** If moreover `Γᵀ Γ` is
invertible, `P_Γ^⊥ E[θ xᵀ] E[x xᵀ]⁻¹ = P_Γ^⊥ B` with `P_Γ^⊥ = I - P_Γ`: the part of `B` orthogonal
to the column space of `Γ` is determined by the second moments of `(x, θ)` and by `P_Γ`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem orthProj_regressionCoef (μ : Measure Ω) (B : Matrix (Fin p) (Fin d) ℝ)
    {Γ : Matrix (Fin p) (Fin r) ℝ} (hΓ : IsUnit (Γᵀ * Γ).det) (x : Ω → Fin d → ℝ)
    (z : Ω → Fin r → ℝ) (hxx : ∀ i j, Integrable (fun ω => x ω i * x ω j) μ)
    (hzx : ∀ i j, Integrable (fun ω => z ω i * x ω j) μ)
    (hS : IsUnit (secondMoment μ x x).det) :
    (1 - colSpaceProj Γ) *
        (secondMoment μ (fun ω => naturalParam B Γ (x ω) (z ω)) x * (secondMoment μ x x)⁻¹) =
      (1 - colSpaceProj Γ) * B := by
  have h0 : (1 - colSpaceProj Γ) * Γ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, colSpaceProj_mul_cancel hΓ, sub_self]
  rw [regressionCoef_naturalParam μ B Γ x z hxx hzx hS, Matrix.mul_add, ← Matrix.mul_assoc, h0,
    Matrix.zero_mul, add_zero]

/-- **Covariance of the confounding component.** If the entries of `w wᵀ` are integrable, then
`E[(Γ w) (Γ w)ᵀ] = Γ E[w wᵀ] Γᵀ`. For a mean-zero `w` with covariance `Σ_w` this is
`Cov(Γ w) = Γ Σ_w Γᵀ`, the residual covariance of `θ` after its regression on `x`; when its `r`-th
largest eigenvalue is positive it determines the projection `P_Γ`
(`Matrix.colSpaceProj_eq_of_mul_mul_transpose_eq`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem secondMoment_latentComponent (μ : Measure Ω) (Γ : Matrix (Fin p) (Fin r) ℝ)
    (w : Ω → Fin r → ℝ) (hww : ∀ i j, Integrable (fun ω => w ω i * w ω j) μ) :
    secondMoment μ (fun ω => Γ *ᵥ w ω) (fun ω => Γ *ᵥ w ω) = Γ * secondMoment μ w w * Γᵀ := by
  have hw' : ∀ i j, Integrable (fun ω => w ω i * (Γ *ᵥ w ω) j) μ := fun i j => by
    have := integrable_mulVec_mul μ Γ w w hww j i
    exact this.congr (Eventually.of_forall fun ω => by simp only [mul_comm])
  rw [secondMoment_mulVec_left μ Γ w _ hw', ← secondMoment_transpose μ (fun ω => Γ *ᵥ w ω) w,
    secondMoment_mulVec_left μ Γ w w hww, transpose_mul, secondMoment_transpose,
    Matrix.mul_assoc]

end Moments

/-! ### Identification from the second moments -/

section Identification

variable {d r : ℕ}

/-- **The direct effects are asymptotically identified by the second moments.** Take two sequences
of models with loadings `Γ_(i,p)`, symmetric latent covariances `Σ_(i,p)`, direct effects `B_(i,p)`
and projection coefficients `D_(i,p)`, `i = 1, 2`, that have, for every `p`, the same residual
covariance `Γ_(1,p) Σ_(1,p) Γ_(1,p)ᵀ = Γ_(2,p) Σ_(2,p) Γ_(2,p)ᵀ` (`secondMoment_latentComponent`)
and the same confounded coefficient `B_(1,p) + Γ_(1,p) D_(1,p) = B_(2,p) + Γ_(2,p) D_(2,p)`, the
regression coefficient of `θ` on `x` (`regressionCoef_naturalParam`). Here `θ` is itself
determined by the conditional mean `A'(θ)` of the expression
(`MathlibExt.Probability.RegularExpFamily.injOn_deriv_logPartition`). Suppose the first model
satisfies the conditions of Proposition 1 (`directEffect_identification`) with `τ_p ≥ c > 0` and
`M`, and both direct effects satisfy `‖B_(i,p,ℓ)‖₁ = o(τ_p)` for each column `ℓ`. Then, eventually,
`P_Γ(1,p) = P_Γ(2,p)`, and `B_(1,p) - B_(2,p) → 0` entrywise: for every `ε > 0`, eventually every
entry has absolute value at most `ε`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1, Proposition 1 ("P_Γ and B can be identified from the first two
moments of x, y asymptotically") and Appendix A. -/
theorem directEffect_asymptotically_identified (Γ₁ Γ₂ : ∀ p : ℕ, Matrix (Fin p) (Fin r) ℝ)
    (Sw₁ Sw₂ : ℕ → Matrix (Fin r) (Fin r) ℝ) (B₁ B₂ : ∀ p : ℕ, Matrix (Fin p) (Fin d) ℝ)
    (D₁ D₂ : ℕ → Matrix (Fin r) (Fin d) ℝ) (τ : ℕ → ℝ)
    (hSw₁ : ∀ p, (Sw₁ p).IsHermitian) (hSw₂ : ∀ p, (Sw₂ p).IsHermitian)
    (hS : ∀ p, Γ₁ p * Sw₁ p * (Γ₁ p)ᵀ = Γ₂ p * Sw₂ p * (Γ₂ p)ᵀ)
    (hF : ∀ p, B₁ p + Γ₁ p * D₁ p = B₂ p + Γ₂ p * D₂ p) (hτ : ∃ c > 0, ∀ p, c ≤ τ p)
    (hspike : ∀ᶠ p in atTop, τ p ≤ sortedEigenvalue (Γ₁ p * Sw₁ p * (Γ₁ p)ᵀ) r) {M : ℝ}
    (hM : ∀ᶠ p in atTop, ∀ j, (Γ₁ p * Sw₁ p * (Γ₁ p)ᵀ) j j ≤ M)
    (hB₁ : ∀ ℓ, (fun p => ∑ j, |B₁ p j ℓ|) =o[atTop] τ)
    (hB₂ : ∀ ℓ, (fun p => ∑ j, |B₂ p j ℓ|) =o[atTop] τ) :
    (∀ᶠ p in atTop, colSpaceProj (Γ₁ p) = colSpaceProj (Γ₂ p)) ∧
      ∀ ε > 0, ∀ᶠ p in atTop, ∀ j ℓ, |B₁ p j ℓ - B₂ p j ℓ| ≤ ε := by
  obtain ⟨c, hc, hcτ⟩ := hτ
  have hτpos : ∀ p, 0 < τ p := fun p => hc.trans_le (hcτ p)
  have hsp₁ : ∀ᶠ p in atTop,
      τ p ≤ sortedEigenvalue (Γ₁ p * Sw₁ p * (Γ₁ p)ᵀ) (Fintype.card (Fin r)) := by
    simpa using hspike
  have hsp₂ : ∀ᶠ p in atTop,
      τ p ≤ sortedEigenvalue (Γ₂ p * Sw₂ p * (Γ₂ p)ᵀ) (Fintype.card (Fin r)) := by
    filter_upwards [hsp₁] with p hp
    exact hS p ▸ hp
  have hP : ∀ᶠ p in atTop, colSpaceProj (Γ₁ p) = colSpaceProj (Γ₂ p) := by
    filter_upwards [hsp₁] with p hp
    exact colSpaceProj_eq_of_mul_mul_transpose_eq (hSw₁ p) (hSw₂ p) (hS p)
      ((hτpos p).trans_le hp)
  refine ⟨hP, fun ε hε => ?_⟩
  have hM₂ : ∀ᶠ p in atTop, ∀ j, (Γ₂ p * Sw₂ p * (Γ₂ p)ᵀ) j j ≤ M := by
    filter_upwards [hM] with p hp
    simpa [hS p] using hp
  obtain ⟨h₁, -⟩ := directEffect_identification Γ₁ Sw₁ B₁ τ hSw₁ ⟨c, hc, hcτ⟩ hspike hM hB₁
  obtain ⟨h₂, -⟩ := directEffect_identification Γ₂ Sw₂ B₂ τ hSw₂ ⟨c, hc, hcτ⟩
    (by simpa using hsp₂) hM₂ hB₂
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε), hsp₁, hsp₂, hP]
    with p hp₁ hp₂ hs₁ hs₂ hPp j ℓ
  have hd₁ := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue (hSw₁ p) (hτpos p) hs₁
  have hd₂ := isUnit_det_transpose_mul_self_of_le_sortedEigenvalue (hSw₂ p) (hτpos p) hs₂
  have hQ : (1 - colSpaceProj (Γ₁ p)) * B₁ p = (1 - colSpaceProj (Γ₂ p)) * B₂ p := by
    have h0₁ : (1 - colSpaceProj (Γ₁ p)) * Γ₁ p = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, colSpaceProj_mul_cancel hd₁, sub_self]
    have h0₂ : (1 - colSpaceProj (Γ₂ p)) * Γ₂ p = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, colSpaceProj_mul_cancel hd₂, sub_self]
    have := congrArg (fun N => (1 - colSpaceProj (Γ₁ p)) * N) (hF p)
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, h0₁, Matrix.zero_mul, add_zero] at this
    rw [this, hPp, h0₂, Matrix.zero_mul, add_zero]
  set Q : Matrix (Fin p) (Fin d) ℝ :=
    (1 - colSpaceProj (Γ₂ p) : Matrix (Fin p) (Fin p) ℝ) * B₂ p with hQdef
  have e₁ : |B₁ p j ℓ - Q j ℓ| ≤ ε / 2 := by
    have := hp₁ j ℓ
    rwa [hQ] at this
  have e₂ : |B₂ p j ℓ - Q j ℓ| ≤ ε / 2 := hp₂ j ℓ
  calc |B₁ p j ℓ - B₂ p j ℓ| = |(B₁ p j ℓ - Q j ℓ) - (B₂ p j ℓ - Q j ℓ)| := by ring_nf
    _ ≤ |B₁ p j ℓ - Q j ℓ| + |B₂ p j ℓ - Q j ℓ| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add e₁ e₂
    _ = ε := add_halves ε


end Identification

end Domains.Biology.Omics.ConfoundedGLM
