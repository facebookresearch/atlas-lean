/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Instances.Complex

/-!
# Large-wavenumber limit of growth rates with a singular diffusion matrix

As the wavenumber parameter `μ → ∞`, the growth rates of a linearised
reaction–cross-diffusion system with a singular diagonalisable diffusion matrix
split into branches converging to the spectrum of a principal submatrix and
branches whose real parts tend to `-∞`.
-/

@[expose] public section

namespace WantedExt.Biology.SingularDiffusionGrowthLimitWanted

open Filter Polynomial
open scoped BigOperators Matrix Topology

/-- The mode matrix `J - μ D̂` of the Laplacian eigenmode with eigenvalue
`μ = k²` for the linearised system `∂ₜu₁ = J u₁ + D̂ ∂ₓₓu₁`. Its complex
eigenvalues are the growth rates `λ` with `det (J - μD̂ - λI) = 0`. -/
def modeMatrix {n : ℕ} (J Dhat : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  J - μ • Dhat

/-- Conjugation by the change-of-basis matrix: `Q⁻¹AQ`. -/
def conjMatrix {n : ℕ} (Q : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Q⁻¹).val * A * Q.val

/-- The principal submatrix of `K` formed by rows and columns `s`. -/
def principalSubmatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Fin n)) : Matrix ↥s ↥s ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- `lam` is a complex eigenvalue (growth rate) of the real matrix `M`. -/
def IsGrowthRate {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (lam : ℂ) : Prop :=
  ∃ v : ι → ℂ, v ≠ 0 ∧ M.map Complex.ofReal *ᵥ v = lam • v

/-- `M` has a complex eigenvalue with positive real part. -/
def HasUnstableGrowthRate {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∃ lam : ℂ, 0 < lam.re ∧ IsGrowthRate M lam

/-- `M` is linearly stable: every complex eigenvalue (growth rate) has negative
real part. At `μ = 0` the mode matrix is `J`, so `IsStableMatrix J` is the
source's background assumption that the homogeneous steady state is stable
without diffusion. -/
def IsStableMatrix {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∀ lam : ℂ, IsGrowthRate M lam → lam.re < 0

/-- The diffusion matrix obtained by replacing the zero diagonal entries of `D`
(positions `s`) with `δ`: `Q diag(D_δ) Q⁻¹` where `D_δ` is `δ` on `s` and `D`
elsewhere. -/
def relaxedDiffusion {n : ℕ} (Q : (Matrix (Fin n) (Fin n) ℝ)ˣ) (D : Fin n → ℝ)
    (s : Finset (Fin n)) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q.val * Matrix.diagonal (fun i => if i ∈ s then δ else D i) * (Q⁻¹).val

/-- **Large-wavenumber limit of growth rates with a singular diagonalisable
diffusion matrix.** Let `D̂` be diagonalisable with `D = Q⁻¹D̂Q` diagonal, whose
diagonal entries vanish exactly on `s` (so `ℓ = s.card` in the source) and are
positive elsewhere. Then `ℓ` eigenvalue branches of the mode matrices `J - μD̂`
converge to the eigenvalues of the principal submatrix `K₁₁` of `K = Q⁻¹JQ` on
`s` (the limits exhaust its characteristic polynomial), while the real parts of
the remaining `n - ℓ` eigenvalue branches tend to `-∞` (the two families
together exhaust the characteristic polynomial of `J - μD̂` for every `μ`). In
particular, if `K₁₁` has an eigenvalue with positive real part, then `J - μD̂`
does for all large `μ`. Under the source's background assumption that `J`
itself is stable (`IsStableMatrix J`, i.e. the homogeneous steady state is
stable without diffusion), replacing the zero diagonal entries by small
`δ > 0` yields a finite band of unstable wavenumbers: for all small `δ > 0`
there is a nontrivial interval `[a, b]` of wavenumbers on which the relaxed
system is unstable, while the relaxed system is stable for all sufficiently
large `μ`, so its unstable wavenumbers are bounded.

Source: E. Villar-Sepúlveda, A. R. Champneys, A. L. Krause, "Designing
reaction-cross-diffusion systems with Turing and wave instabilities", Journal of
Mathematical Biology (2025), Eqs. (1)–(3) and Lemma 1,
https://doi.org/10.1007/s00285-025-02274-1. -/
theorem_wanted singular_diffusion_growth_limit
    {n : ℕ} (J Dhat : Matrix (Fin n) (Fin n) ℝ)
    (Q : (Matrix (Fin n) (Fin n) ℝ)ˣ) (D : Fin n → ℝ)
    (hD : conjMatrix Q Dhat = Matrix.diagonal D)
    (s : Finset (Fin n))
    (hzero : ∀ i ∈ s, D i = 0)
    (hpos : ∀ i ∉ s, 0 < D i) :
    (∃ (Λ : ↥s → ℝ → ℂ) (ν : ↥s → ℂ) (Ξ : { i : Fin n // i ∉ s } → ℝ → ℂ),
      (∀ (i : ↥s) (μ : ℝ), IsGrowthRate (modeMatrix J Dhat μ) (Λ i μ)) ∧
      (∀ i : ↥s, Tendsto (Λ i) atTop (𝓝 (ν i))) ∧
      ((principalSubmatrix (conjMatrix Q J) s).map Complex.ofReal).charpoly =
        ∏ i : ↥s, (X - C (ν i)) ∧
      (∀ (i : { i : Fin n // i ∉ s }) (μ : ℝ),
        IsGrowthRate (modeMatrix J Dhat μ) (Ξ i μ)) ∧
      (∀ i : { i : Fin n // i ∉ s },
        Tendsto (fun μ => (Ξ i μ).re) atTop atBot) ∧
      (∀ μ : ℝ, ((modeMatrix J Dhat μ).map Complex.ofReal).charpoly =
        (∏ i : ↥s, (X - C (Λ i μ))) *
          ∏ i : { i : Fin n // i ∉ s }, (X - C (Ξ i μ)))) ∧
    (HasUnstableGrowthRate (principalSubmatrix (conjMatrix Q J) s) →
      (∀ᶠ μ in atTop, HasUnstableGrowthRate (modeMatrix J Dhat μ)) ∧
      (IsStableMatrix J →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo 0 δ₀,
          (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧
            ∀ μ ∈ Set.Icc a b,
              HasUnstableGrowthRate
                (modeMatrix J (relaxedDiffusion Q D s δ) μ)) ∧
          (∀ᶠ μ in atTop,
            IsStableMatrix (modeMatrix J (relaxedDiffusion Q D s δ) μ))))

end WantedExt.Biology.SingularDiffusionGrowthLimitWanted
