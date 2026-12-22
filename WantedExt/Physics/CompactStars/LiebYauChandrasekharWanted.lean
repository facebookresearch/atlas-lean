/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Lieb–Yau: the Chandrasekhar limit as a theorem of quantum mechanics -/

open MeasureTheory Filter Set Topology

namespace WantedExt.Physics.CompactStars

@[expose] public section

/-- Fourier transform `φ̂(ξ) = ∫ e^{-2πi Σᵢ ⟨xᵢ, ξᵢ⟩} φ(x) dx` on the configuration space
`(ℝ³)ᴺ`; the physical momentum of particle `i` is `2π ξᵢ` (units `ħ = c = 1`). -/
noncomputable def starLYFourier {N : ℕ} (φ : (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, inner ℝ (x i) (ξ i) : ℝ) : ℂ)) * φ x

/-- Relativistic kinetic symbol `Σᵢ (√(4π²|ξᵢ|² + m²) - m)` of `Σᵢ (√(-Δᵢ + m²) - m)`. -/
noncomputable def starLYKineticSymbol (m : ℝ) {N : ℕ}
    (ξ : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, (Real.sqrt (4 * Real.pi ^ 2 * ‖ξ i‖ ^ 2 + m ^ 2) - m)

/-- Pair Coulomb weight `Σ_{i<j} 1/|xᵢ - xⱼ|`. -/
noncomputable def starLYPairWeight {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j, if i < j then 1 / ‖x i - x j‖ else 0

/-- Kinetic quadratic form `Σ_σ ∫ Σᵢ (√(4π²|ξᵢ|² + m²) - m) |ψ̂_σ(ξ)|² dξ` of a wave function
`ψ σ x` with spin labels `σ : Fin N → Fin q`. -/
noncomputable def starLYKinetic (m : ℝ) {N q : ℕ}
    (ψ : (Fin N → Fin q) → (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) : ℝ :=
  ∑ σ, ∫ ξ, starLYKineticSymbol m ξ * ‖starLYFourier (ψ σ) ξ‖ ^ 2

/-- Coulomb quadratic form `Σ_σ ∫ Σ_{i<j} |ψ_σ(x)|² / |xᵢ - xⱼ| dx`. -/
noncomputable def starLYCoulomb {N q : ℕ}
    (ψ : (Fin N → Fin q) → (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) : ℝ :=
  ∑ σ, ∫ x, starLYPairWeight x * ‖ψ σ x‖ ^ 2

/-- Normalized fermionic states in the form domain of `H_N`: each component is measurable and
square integrable, `Σ_σ ∫ |ψ_σ|² = 1`, `ψ` is antisymmetric under simultaneous permutation of
positions and spins, `ψ(σ ∘ τ)(x ∘ τ) = sgn(τ) ψ(σ)(x)`, and both quadratic-form integrands are
integrable. -/
def starLYAdmissible (m : ℝ) (N q : ℕ)
    (ψ : (Fin N → Fin q) → (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ) : Prop :=
  (∀ σ, AEStronglyMeasurable (ψ σ) volume ∧ Integrable (ψ σ) ∧
    Integrable (fun x => ‖ψ σ x‖ ^ 2)) ∧
  (∑ σ, ∫ x, ‖ψ σ x‖ ^ 2) = 1 ∧
  (∀ (τ : Equiv.Perm (Fin N)) (σ : Fin N → Fin q) (x : Fin N → EuclideanSpace ℝ (Fin 3)),
    ψ (σ ∘ τ) (x ∘ τ) = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * ψ σ x) ∧
  (∀ σ, Integrable (fun ξ => starLYKineticSymbol m ξ * ‖starLYFourier (ψ σ) ξ‖ ^ 2)) ∧
  (∀ σ, Integrable (fun x => starLYPairWeight x * ‖ψ σ x‖ ^ 2))

/-- Quantum ground-state energy `E^Q(N, κ) = inf ⟨ψ, H_N ψ⟩ ∈ [-∞, 0]` of
`H_N = Σᵢ (√(-Δᵢ + m²) - m) - κ Σ_{i<j} |xᵢ - xⱼ|⁻¹` over admissible fermionic states. -/
noncomputable def starLYQuantumEnergy (m : ℝ) (N q : ℕ) (κ : ℝ) : EReal :=
  ⨅ (ψ : (Fin N → Fin q) → (Fin N → EuclideanSpace ℝ (Fin 3)) → ℂ)
    (_ : starLYAdmissible m N q ψ), ((starLYKinetic m ψ - κ * starLYCoulomb ψ : ℝ) : EReal)

/-- Fermi momentum `p_F(ρ) = (6π²ρ/q)^{1/3}`. -/
noncomputable def starLYFermiMomentum (q : ℕ) (ρ : ℝ) : ℝ :=
  (6 * Real.pi ^ 2 * ρ / q) ^ (1 / 3 : ℝ)

/-- Free Fermi-gas kinetic energy density
`j(ρ) = q/(2π)³ ∫_{|p| ≤ p_F(ρ)} (√(p² + m²) - m) dp`
`= q/(2π)³ · 4π ∫₀^{p_F} s²(√(s² + m²) - m) ds`. -/
noncomputable def starLYKineticDensity (m : ℝ) (q : ℕ) (ρ : ℝ) : ℝ :=
  q / (2 * Real.pi) ^ 3 *
    (4 * Real.pi * ∫ s in (0 : ℝ)..starLYFermiMomentum q ρ, s ^ 2 * (Real.sqrt (s ^ 2 + m ^ 2) - m))

/-- Gravitational self-interaction `D(ρ) = ∫∫ ρ(x)ρ(y)/|x - y| dx dy`. -/
noncomputable def starLYSelfEnergy (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x, ∫ y, ρ x * ρ y / ‖x - y‖

/-- Chandrasekhar functional `E^Ch(ρ) = ∫ j(ρ(x)) dx - (κ/2) D(ρ)`. -/
noncomputable def starLYChandrasekharFunctional (m : ℝ) (q : ℕ) (κ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ x, starLYKineticDensity m q (ρ x)) - κ / 2 * starLYSelfEnergy ρ

/-- Admissible densities of particle number `N`: `ρ ≥ 0`, `ρ ∈ L¹ ∩ L^{4/3}`, `∫ ρ = N`, and the
integrand of `D(ρ)` is integrable on `ℝ³ × ℝ³`. -/
def starLYDensityAdmissible (N : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∀ x, 0 ≤ ρ x) ∧ Integrable ρ ∧ (∫ x, ρ x) = N ∧
  Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) ∧
  Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
    ρ z.1 * ρ z.2 / ‖z.1 - z.2‖)

/-- Semiclassical energy `E^Ch(N, κ) = inf {E^Ch(ρ) : ρ admissible, ∫ ρ = N}`. -/
noncomputable def starLYChandrasekharEnergy (m : ℝ) (q : ℕ) (κ N : ℝ) : EReal :=
  ⨅ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (_ : starLYDensityAdmissible N ρ),
    ((starLYChandrasekharFunctional m q κ ρ : ℝ) : EReal)

/-- Best constant `C_*` in `D(ρ) ≤ C (∫ ρ)^{2/3} ∫ ρ^{4/3}` over nonnegative
`ρ ∈ L¹ ∩ L^{4/3}`. -/
noncomputable def starLYBestConstant : ℝ :=
  sInf {C : ℝ | ∀ ρ : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ x, 0 ≤ ρ x) → Integrable ρ →
    Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) →
    starLYSelfEnergy ρ ≤ C * (∫ x, ρ x) ^ (2 / 3 : ℝ) * ∫ x, ρ x ^ (4 / 3 : ℝ)}

/-- Critical coupling `τ_c = (3/2) (6π²/q)^{1/3} C_*⁻¹`. -/
noncomputable def starLYCriticalCoupling (q : ℕ) : ℝ :=
  3 / 2 * (6 * Real.pi ^ 2 / q) ^ (1 / 3 : ℝ) / starLYBestConstant

end

/-- **Lieb–Yau theorem.** Fix particle mass `m > 0`, `q ≥ 1` spin states and `τ > 0`, and put
`κ = τ N^{-2/3}`. If `τ < τ_c`, then for all large `N` the quantum energy `E^Q(N, κ)` is finite,
`E^Q(N, κ) / E^Ch(N, κ) → 1` as `N → ∞`, and for every `N ≥ 1` the Chandrasekhar functional has a
minimizer among admissible densities of mass `N`, unique up to translation (a.e.). If `τ > τ_c`,
then `E^Q(N, κ) = -∞` for all large `N`.

Sources: E. H. Lieb and H.-T. Yau, "The Chandrasekhar theory of stellar collapse as the limit of
quantum mechanics", Comm. Math. Phys. 112 (1987), 147–174, main theorems,
<https://doi.org/10.1007/BF01217684>; E. H. Lieb and H.-T. Yau, "A rigorous examination of the
Chandrasekhar theory of stellar collapse", Astrophys. J. 323 (1987), 140–144,
<https://doi.org/10.1086/165813>. -/
public theorem_wanted lieb_yau_chandrasekhar_limit (m : ℝ) (hm : 0 < m) (q : ℕ) (hq : 0 < q)
    (τ : ℝ) (hτ : 0 < τ) :
    let κ : ℕ → ℝ := fun N => τ * (N : ℝ) ^ (-(2 / 3 : ℝ))
    (τ < starLYCriticalCoupling q →
      (∀ᶠ N in atTop, starLYQuantumEnergy m N q (κ N) ≠ ⊥) ∧
      Tendsto (fun N : ℕ => (starLYQuantumEnergy m N q (κ N)).toReal /
        (starLYChandrasekharEnergy m q (κ N) N).toReal) atTop (𝓝 1) ∧
      ∀ N : ℕ, 0 < N → ∃ ρ : EuclideanSpace ℝ (Fin 3) → ℝ,
        starLYDensityAdmissible N ρ ∧
        ((starLYChandrasekharFunctional m q (κ N) ρ : ℝ) : EReal) =
          starLYChandrasekharEnergy m q (κ N) N ∧
        ∀ ρ' : EuclideanSpace ℝ (Fin 3) → ℝ, starLYDensityAdmissible N ρ' →
          ((starLYChandrasekharFunctional m q (κ N) ρ' : ℝ) : EReal) =
            starLYChandrasekharEnergy m q (κ N) N →
          ∃ a : EuclideanSpace ℝ (Fin 3), ρ' =ᵐ[volume] fun x => ρ (x - a)) ∧
    (starLYCriticalCoupling q < τ → ∀ᶠ N in atTop, starLYQuantumEnergy m N q (κ N) = ⊥)

end WantedExt.Physics.CompactStars
