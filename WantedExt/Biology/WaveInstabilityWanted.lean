/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Domains.Biology.Dynamics.TuringPatterns

/-!
# Wave instability needs at least three components

An `n`-component reaction–diffusion system `∂ₜ u = D ∇² u + f(u)` with diagonal diffusion matrix
`D = diag(D₁, …, Dₙ)`, `Dᵢ ≥ 0`, linearized at a homogeneous equilibrium `P` with Jacobian
`J = J_u f(P)`, evolves the Fourier mode with `|k|² = μ` under `J - μ D`. The equilibrium is
stable without diffusion when `J` is Hurwitz. A *wave (neutral) mode* is a `μ > 0` at which
`J - μ D` has eigenvalues `±iω`, `ω ≠ 0`; a *wave instability* is a `μ > 0` at which `J - μ D`
has a nonreal pair of eigenvalues with positive real part. Eigenvalues are the complex
eigenvalues of the real matrix, the spectrum of its complexification as in `Matrix.IsHurwitz`.

For two components neither occurs. For three components both occur as soon as some
`2 × 2` principal submatrix of `J` has positive trace and positive determinant, and such
stable three-component Jacobians exist, so three is the least number of components that allows
a wave instability.

## References

* E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave instabilities in
  reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39, Section 3: Lemma 8 (two components) and
  Proposition 1 (three components, where its proof finds the neutral mode). The nonreal pair with
  positive real part for three components is derived here.
-/

@[expose] public section

namespace WantedExt.Biology.WaveInstabilityWanted

open MathlibExt.Biology.Dynamics.TuringPatterns

/-- A real square matrix `M` has a pair `±iω`, `ω ≠ 0`, of nonzero purely imaginary complex
eigenvalues. For `M = J - μ D` this says that `μ` is a wave (neutral) mode. -/
def HasImaginaryPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ ω : ℝ, ω ≠ 0 ∧ (ω : ℂ) * Complex.I ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ∧
    -((ω : ℂ) * Complex.I) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))

/-- A real square matrix `M` has a nonreal pair `z, z̄` of complex eigenvalues with positive real
part. For `M = J - μ D` this says that `μ` is a wave instability. -/
def HasUnstableNonrealPair {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), z.im ≠ 0 ∧ 0 < z.re ∧
    starRingEnd ℂ z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ))

/-- An `n`-component reaction–diffusion system has a wave instability around an equilibrium
that is stable without diffusion: there are a Hurwitz Jacobian `J`, diffusion rates
`D₁, …, Dₙ ≥ 0` and `μ > 0` such that `J - μ diag(D₁, …, Dₙ)` has a nonreal pair of eigenvalues
with positive real part. -/
def HasWaveInstability (n : ℕ) : Prop :=
  ∃ J : Matrix (Fin n) (Fin n) ℝ, J.IsHurwitz ∧
    ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
      ∃ μ : ℝ, 0 < μ ∧ HasUnstableNonrealPair (J - μ • Matrix.diagonal d)

/-- **Wave instability needs at least three components.** Let `J` be the Jacobian of the
kinetics at a homogeneous equilibrium `P` that is stable without diffusion (`J` is Hurwitz), and
let the Fourier mode with `|k|² = μ > 0` evolve under `J - μ D` for a diagonal diffusion matrix
`D ≥ 0`.

(i) For two components, `D = diag(d_u, d_v)` with `d_u, d_v ≥ 0` and `μ = k²` with `k ≠ 0`, the
matrix `J - μ D` (`modeMatrix J d_u d_v k`) has neither a pair `±iω`, `ω ≠ 0`, of eigenvalues
(a wave neutral mode) nor a nonreal pair of eigenvalues with positive real part (a wave
instability).

(ii) For three components, if there are indices `i₁ < i₂` with `J i₁ i₁ + J i₂ i₂ > 0` and
principal minor `det J[{i₁, i₂}] > 0`, then there are diffusion rates `D₁, D₂, D₃ ≥ 0`, of the form
`D_{i₁} = D_{i₂} = 0 < D_{i₃}` with `i₃` the remaining index, and `μ* > 0` such that
`J - μ* D` has eigenvalues `±iω` with `ω ≠ 0`, and there are `μ > μ*` arbitrarily close to `μ*`
at which `J - μ D` has a nonreal pair of eigenvalues with positive real part.

(iii) Hence three is the minimal number of components for a wave instability: three is the least
`n` for which some Hurwitz `n × n` Jacobian, some diagonal `D ≥ 0` and some `μ > 0` make
`J - μ D` have a nonreal pair of eigenvalues with positive real part. (No such `J` exists for
`n ≤ 1`, where every eigenvalue is real, nor for `n = 2` by (i); for `n = 3`, (ii) applies for
instance to `J = [[1, 0, 1], [0, 2, 1], [8, -27, -6]]`, whose characteristic polynomial is
`(z + 1)³`, with `i₁, i₂` the first two indices.)

The source proves (i) (Lemma 8) and the neutral-mode part of (ii) (Proposition 1 and its proof,
which take `D_{i₁} = D_{i₂} = 0` and find `μ*` with Lemmas 9 and 11), and it states (Proposition 1)
that, in its sense of a wave instability (a pure imaginary pair), three is the minimal number of
components. The crossing in (ii), and for `n = 3` in (iii) the nonreal pair of eigenvalues with
positive real part and the example `J`, are derived here.

Source: E. Villar-Sepúlveda and A. R. Champneys, "General conditions for Turing and wave
instabilities in reaction–diffusion systems", J. Math. Biol. 86 (2023), 39, Section 3, Lemmas 8–11,
Proposition 1 and its proof (pp. 13–16), https://doi.org/10.1007/s00285-023-01870-3. -/
public theorem_wanted waveInstability_needs_three_components :
    (∀ J : Matrix (Fin 2) (Fin 2) ℝ, J.IsHurwitz →
      ∀ du dv k : ℝ, 0 ≤ du → 0 ≤ dv → k ≠ 0 →
        ¬ HasImaginaryPair (modeMatrix J du dv k) ∧
          ¬ HasUnstableNonrealPair (modeMatrix J du dv k)) ∧
    (∀ J : Matrix (Fin 3) (Fin 3) ℝ, J.IsHurwitz →
      ∀ i₁ i₂ : Fin 3, i₁ < i₂ → 0 < J i₁ i₁ + J i₂ i₂ →
        0 < (J.submatrix ![i₁, i₂] ![i₁, i₂]).det →
        ∃ d : Fin 3 → ℝ, (∀ i, 0 ≤ d i) ∧ d i₁ = 0 ∧ d i₂ = 0 ∧
          (∀ i, i ≠ i₁ → i ≠ i₂ → 0 < d i) ∧
          ∃ μstar : ℝ, 0 < μstar ∧ HasImaginaryPair (J - μstar • Matrix.diagonal d) ∧
            ∀ ε > 0, ∃ μ : ℝ, μstar < μ ∧ μ < μstar + ε ∧
              HasUnstableNonrealPair (J - μ • Matrix.diagonal d)) ∧
    IsLeast {n : ℕ | HasWaveInstability n} 3

end WantedExt.Biology.WaveInstabilityWanted
