/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GREMLREML
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace WantedExt.Biology.EMMASpectralReductionWanted

open Matrix WithLp MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.GREMLREML
open MathlibExt.Probability.Statistics.LinearModel

/-- The full Gaussian log-likelihood with mean `X β` and covariance
`gremlCov C (v, v δ)`, where `C = Z K Zᵀ` and `v = σ_g²`. -/
noncomputable def fullLogLik {n q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (β : Fin q → ℝ)
    (v δ : ℝ) : ℝ :=
  Real.log (multivariateGaussianPDFReal (toLp 2 (X *ᵥ β))
    (gremlCov C (v, v * δ)) (toLp 2 y))

/-- The generalized least-squares estimate for `H_δ = C + δ I`.
Its statistical interpretation requires positive definite `H_δ` and full column rank of `X`. -/
noncomputable def glsEstimate {n q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (δ : ℝ) : Fin q → ℝ :=
  (Xᵀ * (C + δ • 1)⁻¹ * X)⁻¹ *ᵥ (Xᵀ *ᵥ ((C + δ • 1)⁻¹ *ᵥ y))

/-- The residual quadratic form `R(δ) = ∑ η_s² / (λ_s + δ)` in spectral coordinates. -/
noncomputable def residualSum {r : ℕ} (lam η : Fin r → ℝ) (δ : ℝ) : ℝ :=
  ∑ s, η s ^ 2 / (lam s + δ)

/-- The profiled spectral log-likelihood. Use `m = n` and the full spectrum for ML,
or `m = n - q` and the residual spectrum for an orthonormal REML contrast. -/
noncomputable def profileLogLik {k : ℕ} (m : ℕ) (d : Fin k → ℝ)
    (R δ : ℝ) : ℝ :=
  (m : ℝ) / 2 * Real.log ((m : ℝ) / (2 * Real.pi)) - (m : ℝ) / 2 -
    (m : ℝ) / 2 * Real.log R - 1 / 2 * ∑ i, Real.log (d i + δ)

/-- The derivative of the profiled spectral criterion, with residual coordinates `η`
and residual eigenvalues `λ`; `d` is the full spectrum for ML or `λ` for REML. -/
noncomputable def profileScore {r k : ℕ} (m : ℕ) (d : Fin k → ℝ)
    (lam η : Fin r → ℝ) (δ : ℝ) : ℝ :=
  (m : ℝ) / 2 * (∑ s, η s ^ 2 / (lam s + δ) ^ 2) / residualSum lam η δ -
    1 / 2 * ∑ i, 1 / (d i + δ)

/-- **EMMA spectral reduction of ML and REML to one variance ratio.** For full-column-rank
`X`, symmetric positive semidefinite kinship `K`, and `C = Z K Zᵀ`, fix any full and
residual eigendecompositions once, independently of `δ`. The residual columns are encoded
using the existing `IsSpectralContrast` predicate on `U_Rᵀ`; their spectral rotation is the
one supplied by `exists_isSpectralContrast`. They span the range of
`S = I - X (Xᵀ X)⁻¹ Xᵀ`, and both spectra are nonnegative.

For `δ = σ_e² / σ_g² > 0`, profiling the Gaussian likelihood over `β` and `σ_g²` gives
`profileLogLik n ξ (R δ) δ`; the variance maximizer is `R δ / n`. Profiling the existing
`remlLogLik` gives `profileLogLik (n - q) λ (R δ) δ`, with variance maximizer
`R δ / (n - q)`. This REML identity is exact for orthonormal contrasts; any other error
contrast changes it by a constant independent of `δ`. Both profile derivatives are
`profileScore`, including the stated REML score, and global maximization reduces to `δ`.

The interior formulas require `q < n` and `y` outside the fixed-effect mean space, the
nonzero-residual case of the source's likelihood equations. These exclude zero residual
sum of squares, for which the positive variance maximizer does not exist. `Z` may be any
real matrix, in particular the incidence matrix in the source's mixed model with independent
Gaussian strain effects and observation noise.

The source's numerical prescription is `O(n³)` spectral preprocessing followed by `O(n)`
evaluation of these finite sums and their derivatives, with a grid search and Newton–Raphson
in `δ`. Operation counts, numerical accuracy, and convergence of that search are computational
context; the conclusions below state the exact likelihood and global-optimization reduction.

Source: H. M. Kang, N. A. Zaitlen, C. M. Wade, A. Kirby, D. Heckerman, M. J. Daly and
E. Eskin, "Efficient control of population structure in model organism association mapping",
Genetics 178 (2008), 1709–1723, Methods (EMMA), equations (1)–(9),
https://doi.org/10.1534/genetics.107.080101. -/
public theorem_wanted logLik_profile {n q t : ℕ} (hq : q < n)
    (X : Matrix (Fin n) (Fin q) ℝ) (hX : IsUnit (Xᵀ * X))
    (Z : Matrix (Fin n) (Fin t) ℝ) (K : Matrix (Fin t) (Fin t) ℝ)
    (hK : K.PosSemidef) (y : Fin n → ℝ)
    (hy : y ∉ Set.range (fun β : Fin q → ℝ => X *ᵥ β))
    (U_F : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ)
    (hF₁ : U_Fᵀ * U_F = 1) (hF₂ : U_F * U_Fᵀ = 1)
    (hF : Z * K * Zᵀ = U_F * diagonal ξ * U_Fᵀ)
    (U_R : Matrix (Fin n) (Fin (n - q)) ℝ) (lam : Fin (n - q) → ℝ)
    (hR : IsSpectralContrast X (Z * K * Zᵀ) U_Rᵀ lam) :
    let C := Z * K * Zᵀ
    let S := (1 : Matrix (Fin n) (Fin n) ℝ) - X * (Xᵀ * X)⁻¹ * Xᵀ
    U_R * U_Rᵀ = S ∧ S * C * S * U_R = U_R * diagonal lam ∧
      (∀ i, 0 ≤ ξ i) ∧ (∀ s, 0 ≤ lam s) ∧
      let η := U_Rᵀ *ᵥ y
      let R := residualSum lam η
      let ℓ_F := fun δ => profileLogLik n ξ (R δ) δ
      let ℓ_R := fun δ => profileLogLik (n - q) lam (R δ) δ
      let β_F := glsEstimate X C y
      let v_F := fun δ => R δ / (n : ℝ)
      let v_R := fun δ => R δ / ((n - q : ℕ) : ℝ)
      (∀ δ : ℝ, 0 < δ →
        (C + δ • 1).PosDef ∧ 0 < R δ ∧ 0 < v_F δ ∧ 0 < v_R δ ∧
        (y - X *ᵥ β_F δ) ⬝ᵥ (C + δ • 1)⁻¹ *ᵥ (y - X *ᵥ β_F δ) = R δ ∧
        IsMaxOn (fun θ : (Fin q → ℝ) × ℝ => fullLogLik X C y θ.1 θ.2 δ)
          {θ | 0 < θ.2} (β_F δ, v_F δ) ∧
        fullLogLik X C y (β_F δ) (v_F δ) δ = ℓ_F δ ∧
        IsMaxOn (fun v => remlLogLik U_Rᵀ (gremlCov C (v, v * δ)) y)
          (Set.Ioi 0) (v_R δ) ∧
        remlLogLik U_Rᵀ (gremlCov C (v_R δ, v_R δ * δ)) y = ℓ_R δ ∧
        HasDerivAt ℓ_F (profileScore n ξ lam η δ) δ ∧
        HasDerivAt ℓ_R (profileScore (n - q) lam lam η δ) δ) ∧
      (∀ A : Matrix (Fin (n - q)) (Fin n) ℝ, IsErrorContrast X A →
        ∃ c : ℝ, ∀ δ : ℝ, 0 < δ →
          IsMaxOn (fun v => remlLogLik A (gremlCov C (v, v * δ)) y)
            (Set.Ioi 0) (v_R δ) ∧
          remlLogLik A (gremlCov C (v_R δ, v_R δ * δ)) y = ℓ_R δ + c) ∧
      (∀ δ : ℝ, 0 < δ →
        (IsMaxOn ℓ_F (Set.Ioi 0) δ ↔
          IsMaxOn (fun θ : ((Fin q → ℝ) × ℝ) × ℝ =>
              fullLogLik X C y θ.1.1 θ.1.2 θ.2)
            {θ | 0 < θ.1.2 ∧ 0 < θ.2} ((β_F δ, v_F δ), δ)) ∧
        (IsMaxOn ℓ_R (Set.Ioi 0) δ ↔
          IsMaxOn (fun θ : ℝ × ℝ =>
              remlLogLik U_Rᵀ (gremlCov C (θ.1, θ.1 * θ.2)) y)
            {θ | 0 < θ.1 ∧ 0 < θ.2} (v_R δ, δ)))

end WantedExt.Biology.EMMASpectralReductionWanted
