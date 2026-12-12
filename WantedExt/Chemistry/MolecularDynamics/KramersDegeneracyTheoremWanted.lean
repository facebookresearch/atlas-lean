/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.MolecularDynamics.MolecularDynamicsModels

/-!
# Kramers' degeneracy theorem for odd-electron molecular systems

If a self-adjoint Hamiltonian commutes with an antiunitary time-reversal operator `Θ` with
`Θ² = -I`, then `ψ` and `Θψ` are orthogonal eigenvectors for the same eigenvalue, and every
eigenspace has even or infinite dimension. For `N` electrons the time reversal
`(Θψ)(x; s) = ∑_{s'} (iσ_y)^{⊗N}_{s s'} conj(ψ(x; s'))` satisfies `Θ² = (-1)^N`, so for an odd
number of electrons in zero magnetic field every eigenvalue of a time-reversal-invariant
electronic Hamiltonian on antisymmetric wavefunctions has even or infinite multiplicity, and
every discrete eigenvalue has even multiplicity.

## Conventions

* Inner products are conjugate-linear in the first argument; antiunitarity is
  `⟪Θψ, Θφ⟫ = ⟪φ, ψ⟫` together with conjugate linearity and bijectivity.
* `iσ_y` is the real matrix with rows `(0, 1)` and `(-1, 0)`, index `0` spin up.
* Multiplicities are complex dimensions of eigenspaces (`relEigenspace`); "even or infinite"
  is stated as: if the eigenspace is finite-dimensional, its dimension is even.

## Sources

* Martin J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20 (1952)
  65–71, https://doi.org/10.1119/1.1933118.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory
open scoped InnerProductSpace

/-- `Θ` is antiunitary: bijective, conjugate-linear, and `⟪Θψ, Θφ⟫ = ⟪φ, ψ⟫`. -/
def IsAntiunitary {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    (Θ : 𝓗 → 𝓗) : Prop :=
  Function.Bijective Θ ∧
    (∀ (a b : ℂ) (ψ φ : 𝓗),
      Θ (a • ψ + b • φ) = (starRingEnd ℂ a) • Θ ψ + (starRingEnd ℂ b) • Θ φ) ∧
    ∀ ψ φ : 𝓗, ⟪Θ ψ, Θ φ⟫_ℂ = ⟪φ, ψ⟫_ℂ

/-- **Kramers' theorem, abstract form.** Let `Θ` be antiunitary with `Θ² = -I` and let `H` be
self-adjoint with `Θ (dom H) = dom H` and `H Θ ψ = Θ H ψ` on `dom H`. Then
(1) `⟪ψ, Θψ⟫ = 0` and `‖Θψ‖ = ‖ψ‖` for every `ψ`;
(2) if `Hψ = Eψ` with `ψ ≠ 0`, then `Θψ` is an eigenvector for the same `E`, linearly
independent of `ψ`;
(3) every eigenspace `ker (H - E)` is `Θ`-invariant and its complex dimension is even or
infinite.

Sources: Martin J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20
(1952) 65–71, https://doi.org/10.1119/1.1933118. -/
public theorem_wanted kramers_degeneracy {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (Θ : 𝓗 → 𝓗) (hΘ : IsAntiunitary Θ)
    (hΘ2 : ∀ ψ, Θ (Θ ψ) = -ψ) (H : 𝓗 →ₗ.[ℂ] 𝓗) (hH : IsSelfAdjoint H)
    (hdom : Θ '' (H.domain : Set 𝓗) = (H.domain : Set 𝓗))
    (hcomm : ∀ (ψ : H.domain) (hΘψ : Θ ψ ∈ H.domain), H ⟨Θ ψ, hΘψ⟩ = Θ (H ψ)) :
    (∀ ψ : 𝓗, ⟪ψ, Θ ψ⟫_ℂ = 0 ∧ ‖Θ ψ‖ = ‖ψ‖) ∧
    (∀ (E : ℝ) (ψ : H.domain), (ψ : 𝓗) ≠ 0 → H ψ = (E : ℂ) • (ψ : 𝓗) →
      ∃ hΘψ : Θ ψ ∈ H.domain, H ⟨Θ ψ, hΘψ⟩ = (E : ℂ) • Θ ψ ∧
        LinearIndependent ℂ ![(ψ : 𝓗), Θ ψ]) ∧
    ∀ E : ℝ,
      (∀ ψ : H.domain, ψ ∈ relEigenspace H ⊤ E →
        ∃ hΘψ : Θ ψ ∈ H.domain, (⟨Θ ψ, hΘψ⟩ : H.domain) ∈ relEigenspace H ⊤ E) ∧
      (FiniteDimensional ℂ (relEigenspace H ⊤ E) →
        Even (Module.finrank ℂ (relEigenspace H ⊤ E)))

/-- The matrix `iσ_y` with rows `(0, 1)` and `(-1, 0)`, index `0` spin up. -/
def iSigmaY : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- The pointwise `N`-electron time reversal
`(Θψ)(x; s) = ∑_{s'} (∏ᵢ (iσ_y)_{sᵢ s'ᵢ}) conj(ψ(x; s'))`, i.e. `(iσ_y)^{⊗N}` applied to the
complex conjugate of `ψ`. -/
def timeReversalPointwise {N : ℕ} (ψ : ElectronConfig N × SpinConfig N → ℂ)
    (z : ElectronConfig N × SpinConfig N) : ℂ :=
  ∑ s' : SpinConfig N, ((∏ i, iSigmaY (z.2 i) (s' i) : ℝ) : ℂ) * starRingEnd ℂ (ψ (z.1, s'))

/-- **Kramers' theorem for `N`-electron molecules.** On `L²((ℝ³ × {↑, ↓})^N)` the time reversal
`(Θψ)(x; s) = (iσ_y)^{⊗N} conj(ψ(x; s))` is a well-defined antiunitary map with
`Θ² = (-1)^N I` that preserves antisymmetry, and it commutes with the clamped-nuclei Coulomb
Hamiltonian of nuclei with charges `Z` at positions `R` (acting as the identity on spin). If `N`
is odd, then for every self-adjoint electronic Hamiltonian `H` commuting with `Θ` (the Coulomb
Hamiltonian, or one with time-reversal-invariant spin terms such as spin–orbit coupling, but not
Zeeman terms), every eigenspace of `H` within the antisymmetric subspace `W` has even or infinite
dimension; in particular every discrete eigenvalue of the electronic Hamiltonian on `W` has even
multiplicity.

Sources: Martin J. Klein, *On a Degeneracy Theorem of Kramers*, American Journal of Physics 20
(1952) 65–71, https://doi.org/10.1119/1.1933118. -/
public theorem_wanted kramers_degeneracy_odd_electron (N K : ℕ) (Z : Fin K → ℝ)
    (R : Fin K → Fin 3 → ℝ) (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N)))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetric ψ) :
    ∃ Θ : Lp ℂ 2 (spinMeasure N) → Lp ℂ 2 (spinMeasure N),
      (∀ ψ, ⇑(Θ ψ) =ᵐ[spinMeasure N] timeReversalPointwise ⇑ψ) ∧
      IsAntiunitary Θ ∧
      (∀ ψ, Θ (Θ ψ) = ((-1 : ℂ) ^ N) • ψ) ∧
      (∀ ψ, ψ ∈ W → Θ ψ ∈ W) ∧
      (∀ H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N),
        IsSpinSchrodingerOperator (electronicPotential Z R) H →
          Θ '' (H.domain : Set (Lp ℂ 2 (spinMeasure N))) = H.domain ∧
          ∀ (ψ : H.domain) (hΘψ : Θ ψ ∈ H.domain), H ⟨Θ ψ, hΘψ⟩ = Θ (H ψ)) ∧
      (Odd N → ∀ H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N),
        IsSelfAdjoint H →
        Θ '' (H.domain : Set (Lp ℂ 2 (spinMeasure N))) = H.domain →
        (∀ (ψ : H.domain) (hΘψ : Θ ψ ∈ H.domain), H ⟨Θ ψ, hΘψ⟩ = Θ (H ψ)) →
        ∀ E : ℝ, FiniteDimensional ℂ (relEigenspace H W E) →
          Even (Module.finrank ℂ (relEigenspace H W E)))

end WantedExt.Chemistry.MolecularDynamics
