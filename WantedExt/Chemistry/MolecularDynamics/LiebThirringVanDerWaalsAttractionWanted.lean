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
# Rigorous van der Waals attraction between neutral atoms

Two neutral atoms with clamped nuclei attract at large separation `R = |y|`: the interaction
energy is at most `-c R⁻⁶` (Lieb–Thirring), and for atoms with nondegenerate ground states on
their symmetry subspaces it equals `-σ R⁻⁶ + O(R⁻⁷)` with an explicit `σ > 0`, with force
asymptotics `∇W(y) = 6σ y / |y|⁸ + O(|y|⁻⁸)` (Anapolitanos–Sigal).

## Conventions

* Atomic units. Atom `A` has nuclear charge `Z_A` at `0` and atom `B` charge `Z_B` at `y`; the
  `N = Z_A + Z_B` electrons are indexed so that `Fin.castAdd` gives the electrons of `A` and
  `Fin.natAdd` those of `B` in the uncoupled (tensor-product) configuration.
* Bottoms of spectra are given as greatest lower bounds (`IsGLB`) of `relSpectrum`, which pins
  them uniquely; the spectra are nonempty and bounded below for Coulomb Hamiltonians.
* Part 2 uses the spin-free formulation. A subspace of prescribed permutation symmetry is the
  range of an orthogonal projection `P_c = ∑_π c(π) P_π` in the group algebra of the electron
  permutations, `(P_π ψ)(x) = ψ(x ∘ π)`, with `c` idempotent under convolution and
  `c(π⁻¹) = conj c(π)`. The atoms use projectors `c_A`, `c_B`; the diatomic Hamiltonian acts on
  the range of its own projector `c_AB` on all `Z_A + Z_B` electrons, compatible with the atomic
  ground states: `P_{c_AB} (ψ_A ⊗ ψ_B) ≠ 0`.
* The Anapolitanos–Sigal threshold hypothesis, that `E_A + E_B` is the lowest two-cluster
  threshold of `H(y)` on `ran P_{c_AB}`, is encoded as `E(y) → E_A + E_B` as `|y| → ∞` together
  with a uniform gap: for large `|y|`, `E(y)` is a simple eigenvalue of `H(y)` on `ran P_{c_AB}`
  at distance at least `η > 0` from the rest of its spectrum, and so from every other two-cluster
  threshold.
* The resolvent in `σ` is encoded by the unique solution `χ` of
  `(H_A ⊗ 1 + 1 ⊗ H_B - E_A - E_B) χ = Φ` in the orthogonal complement of `ψ_A ⊗ ψ_B` within the
  tensor product of the atomic subspaces, where the operator is bounded below by the gap; then
  `σ = ⟪Φ, χ⟫`. The operator `H_A ⊗ 1 + 1 ⊗ H_B` is the Schrödinger operator with both nuclei at
  the origin of their own electrons' coordinates, so `d_B = ∑_{j ∈ B} x_j` there.

## Sources

* Elliott H. Lieb and Walter E. Thirring, *Universal nature of van der Waals forces for Coulomb
  systems*, Physical Review A 34 (1986) 40–46, https://doi.org/10.1103/physreva.34.40.
* Ioannis Anapolitanos and Israel Michael Sigal, *Long-Range Behavior of the van der Waals
  Force*, Communications on Pure and Applied Mathematics 70 (2017) 1633–1671,
  https://doi.org/10.1002/cpa.21695.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- Nuclear charges `(Z_A, Z_B)` of the diatomic system. -/
def diatomicCharges (ZA ZB : ℕ) : Fin 2 → ℝ :=
  ![(ZA : ℝ), (ZB : ℝ)]

/-- Nuclear positions `(0, y)` of the diatomic system. -/
def diatomicPositions (y : Fin 3 → ℝ) : Fin 2 → Fin 3 → ℝ :=
  ![0, y]

/-- The clamped-nuclei potential of a diatomic molecule with nuclei `Z_A` at `0` and `Z_B` at
`y`, including the nuclear repulsion `Z_A Z_B / |y|`. -/
def diatomicPotential (ZA ZB : ℕ) (y : Fin 3 → ℝ) (x : ElectronConfig (ZA + ZB)) : ℝ :=
  electronicPotential (diatomicCharges ZA ZB) (diatomicPositions y) x +
    nuclearRepulsion (diatomicCharges ZA ZB) (diatomicPositions y)

/-- The potential of an isolated atom with `Z` electrons and nuclear charge `Z` at the origin. -/
def atomicPotential (Z : ℕ) (x : ElectronConfig Z) : ℝ :=
  electronicPotential ![(Z : ℝ)] ![0] x

/-- The electrons of atom `A` in a configuration of `Z_A + Z_B` electrons. -/
def electronsA {ZA ZB : ℕ} (x : ElectronConfig (ZA + ZB)) : ElectronConfig ZA :=
  fun i => x (Fin.castAdd ZB i)

/-- The electrons of atom `B` in a configuration of `Z_A + Z_B` electrons. -/
def electronsB {ZA ZB : ℕ} (x : ElectronConfig (ZA + ZB)) : ElectronConfig ZB :=
  fun j => x (Fin.natAdd ZA j)

/-- The potential of `H_A ⊗ 1 + 1 ⊗ H_B`: two non-interacting atoms, each with its nucleus at
the origin of its own electrons' coordinates. -/
def uncoupledPotential (ZA ZB : ℕ) (x : ElectronConfig (ZA + ZB)) : ℝ :=
  atomicPotential ZA (electronsA x) + atomicPotential ZB (electronsB x)

/-- **Lieb–Thirring van der Waals bound.** For neutral atoms `A`, `B` (spin and antisymmetry
included), with `E(y)` the bottom of the spectrum of the clamped-nuclei Hamiltonian including
nuclear repulsion on antisymmetric wavefunctions and `E_A`, `E_B` the atomic ground-state
energies, there are `c > 0` and `R₀` with `E(y) - E_A - E_B ≤ -c |y|⁻⁶` for `|y| ≥ R₀`.

Sources: Elliott H. Lieb and Walter E. Thirring, *Universal nature of van der Waals forces for
Coulomb systems*, Physical Review A 34 (1986) 40–46, https://doi.org/10.1103/physreva.34.40. -/
public theorem_wanted lieb_thirring_van_der_waals (ZA ZB : ℕ) (hZA : 0 < ZA) (hZB : 0 < ZB)
    (W : Submodule ℂ (Lp ℂ 2 (spinMeasure (ZA + ZB))))
    (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetric ψ)
    (WA : Submodule ℂ (Lp ℂ 2 (spinMeasure ZA))) (hWA : ∀ ψ, ψ ∈ WA ↔ IsAntisymmetric ψ)
    (WB : Submodule ℂ (Lp ℂ 2 (spinMeasure ZB))) (hWB : ∀ ψ, ψ ∈ WB ↔ IsAntisymmetric ψ)
    (H : (Fin 3 → ℝ) →
      Lp ℂ 2 (spinMeasure (ZA + ZB)) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure (ZA + ZB)))
    (hH : ∀ y, y ≠ 0 → IsSpinSchrodingerOperator (diatomicPotential ZA ZB y) (H y))
    (HA : Lp ℂ 2 (spinMeasure ZA) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure ZA))
    (hHA : IsSpinSchrodingerOperator (atomicPotential ZA) HA)
    (HB : Lp ℂ 2 (spinMeasure ZB) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure ZB))
    (hHB : IsSpinSchrodingerOperator (atomicPotential ZB) HB)
    (E : (Fin 3 → ℝ) → ℝ) (hE : ∀ y, y ≠ 0 → IsGLB (relSpectrum (H y) W) (E y))
    (EA EB : ℝ) (hEA : IsGLB (relSpectrum HA WA) EA) (hEB : IsGLB (relSpectrum HB WB) EB) :
    ∃ c > 0, ∃ R₀ > 0, ∀ y : Fin 3 → ℝ, R₀ ≤ dist3 y 0 →
      E y - EA - EB ≤ -c / dist3 y 0 ^ 6

/-- Coefficients `c` of an orthogonal projection `∑_π c(π) P_π` in the group algebra of the
permutations of `n` electrons: idempotent under convolution, `c(π⁻¹) = conj c(π)`, nonzero. -/
def IsPermutationProjector {n : ℕ} (c : Equiv.Perm (Fin n) → ℂ) : Prop :=
  (∀ ρ, ∑ σ, c σ * c (σ⁻¹ * ρ) = c ρ) ∧ (∀ π, c π⁻¹ = starRingEnd ℂ (c π)) ∧ c ≠ 0

/-- The symmetry subspace of `L²(ℝ^{3n})` given by a projector `c`: the `ψ` with
`ψ = ∑_π c(π) ψ(· ∘ π)` almost everywhere. -/
def symmetrySubspaceSet {n : ℕ} (c : Equiv.Perm (Fin n) → ℂ) :
    Set (Lp ℂ 2 (volume : Measure (ElectronConfig n))) :=
  {ψ | ⇑ψ =ᵐ[volume] fun x => ∑ π, c π * ψ (fun i => x (π i))}

/-- The tensor product `WA ⊗ WB`: the closed span of the products `φ_A(x_A) φ_B(x_B)` with
`φ_A ∈ WA` and `φ_B ∈ WB`, in `L²(ℝ^{3(Z_A + Z_B)})`. -/
def tensorSubspace (ZA ZB : ℕ) (WA : Set (Lp ℂ 2 (volume : Measure (ElectronConfig ZA))))
    (WB : Set (Lp ℂ 2 (volume : Measure (ElectronConfig ZB)))) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB)))) :=
  (Submodule.span ℂ {ψ : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))) |
    ∃ φA : Lp ℂ 2 (volume : Measure (ElectronConfig ZA)), φA ∈ WA ∧
    ∃ φB : Lp ℂ 2 (volume : Measure (ElectronConfig ZB)), φB ∈ WB ∧
    ⇑ψ =ᵐ[volume] fun x : ElectronConfig (ZA + ZB) =>
      φA (electronsA x) * φB (electronsB x)}).topologicalClosure

/-- The dipole–dipole function `f = d_A · d_B - 3 (d_A · ŷ)(d_B · ŷ)` of the uncoupled
configuration, with `d_A = ∑_{i ∈ A} x_i` and `d_B = ∑_{j ∈ B} x_j` (each atom centred at its own
origin). -/
def dipoleDipole (ZA ZB : ℕ) (yhat : Fin 3 → ℝ) (x : ElectronConfig (ZA + ZB)) : ℝ :=
  let dA : Fin 3 → ℝ := fun a => ∑ i, electronsA x i a
  let dB : Fin 3 → ℝ := fun a => ∑ j, electronsB x j a
  (∑ a, dA a * dB a) - 3 * (∑ a, dA a * yhat a) * (∑ a, dB a * yhat a)

/-- **Anapolitanos–Sigal van der Waals asymptotics (spin-free formulation).** Let the atomic
Hamiltonians `H_A`, `H_B` act on subspaces of prescribed permutation symmetry, with bottoms of
spectra `E_A`, `E_B` that are simple isolated eigenvalues (discrete spectrum of multiplicity one)
with normalized ground states `ψ_A`, `ψ_B`. Let the diatomic Hamiltonian `H(y)` act on the range
of a symmetry projector `P_{c_AB}` with `P_{c_AB} (ψ_A ⊗ ψ_B) ≠ 0`, with bottom of spectrum
`E(y)`, and assume `E_A + E_B` is the lowest two-cluster threshold there (see the module
docstring). Let `W(y) = E(y) - E_A - E_B`. Then there is `σ > 0` such that for every unit
vector `ŷ`, `Φ = f ψ_A ⊗ ψ_B` is orthogonal to `ψ_A ⊗ ψ_B` and
`σ = ⟪Φ, (H_A ⊗ 1 + 1 ⊗ H_B - E_A - E_B)⁻¹ Φ⟫` (resolvent on the complement of `ψ_A ⊗ ψ_B` in
the tensor product of the atomic subspaces), so `σ` is independent of `ŷ`; and as `|y| → ∞`,
`W(y) = -σ / |y|⁶ + O(|y|⁻⁷)` and `∇W(y) = 6σ y / |y|⁸ + O(|y|⁻⁸)`.

Sources: Ioannis Anapolitanos and Israel Michael Sigal, *Long-Range Behavior of the van der
Waals Force*, Communications on Pure and Applied Mathematics 70 (2017) 1633–1671,
https://doi.org/10.1002/cpa.21695. -/
public theorem_wanted anapolitanos_sigal_van_der_waals (ZA ZB : ℕ) (hZA : 0 < ZA) (hZB : 0 < ZB)
    (cA : Equiv.Perm (Fin ZA) → ℂ) (hcA : IsPermutationProjector cA)
    (cB : Equiv.Perm (Fin ZB) → ℂ) (hcB : IsPermutationProjector cB)
    (cAB : Equiv.Perm (Fin (ZA + ZB)) → ℂ) (hcAB : IsPermutationProjector cAB)
    (WA : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig ZA))))
    (hWA : (WA : Set _) = symmetrySubspaceSet cA)
    (WB : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig ZB))))
    (hWB : (WB : Set _) = symmetrySubspaceSet cB)
    (WAB : Submodule ℂ (Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB)))))
    (hWAB : (WAB : Set _) = symmetrySubspaceSet cAB)
    (H : (Fin 3 → ℝ) → Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hH : ∀ y, y ≠ 0 → IsSchrodingerOperator (diatomicPotential ZA ZB y) (H y))
    (HA : Lp ℂ 2 (volume : Measure (ElectronConfig ZA)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig ZA)))
    (hHA : IsSchrodingerOperator (atomicPotential ZA) HA)
    (HB : Lp ℂ 2 (volume : Measure (ElectronConfig ZB)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig ZB)))
    (hHB : IsSchrodingerOperator (atomicPotential ZB) HB)
    (HAB : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hHAB : IsSchrodingerOperator (uncoupledPotential ZA ZB) HAB)
    (E : (Fin 3 → ℝ) → ℝ) (hE : ∀ y, y ≠ 0 → IsGLB (relSpectrum (H y) WAB) (E y))
    (EA EB : ℝ) (hEA : IsGLB (relSpectrum HA WA) EA) (hEB : IsGLB (relSpectrum HB WB) EB)
    (hEAsimple : EA ∈ relDiscreteSpectrum HA WA ∧
      Module.finrank ℂ (relEigenspace HA WA EA) = 1)
    (hEBsimple : EB ∈ relDiscreteSpectrum HB WB ∧
      Module.finrank ℂ (relEigenspace HB WB EB) = 1)
    (ψA : HA.domain) (hψA : ψA ∈ relEigenspace HA WA EA) (hψAn : ‖ψA.1‖ = 1)
    (ψB : HB.domain) (hψB : ψB ∈ relEigenspace HB WB EB) (hψBn : ‖ψB.1‖ = 1)
    (ψAB : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hψAB : ⇑ψAB =ᵐ[volume] fun x : ElectronConfig (ZA + ZB) =>
      ψA.1 (electronsA x) * ψB.1 (electronsB x))
    (ψABsym : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))))
    (hψABsym : ⇑ψABsym =ᵐ[volume] fun x : ElectronConfig (ZA + ZB) =>
      ∑ π, cAB π * ψAB (fun i => x (π i)))
    (hcompat : ψABsym ≠ 0)
    (hthreshold : Tendsto E (comap (fun y => dist3 y 0) atTop) (𝓝 (EA + EB)))
    (hgap : ∃ η > 0, ∃ R₁ : ℝ, ∀ y : Fin 3 → ℝ, R₁ ≤ dist3 y 0 →
      Module.finrank ℂ (relEigenspace (H y) WAB (E y)) = 1 ∧
      ∀ E' ∈ relSpectrum (H y) WAB, E' ≠ E y → E y + η ≤ E') :
    ∃ σ : ℝ, 0 < σ ∧
      (∀ yhat : Fin 3 → ℝ, dist3 yhat 0 = 1 →
        ∃ Φ : Lp ℂ 2 (volume : Measure (ElectronConfig (ZA + ZB))),
          ⇑Φ =ᵐ[volume] (fun x : ElectronConfig (ZA + ZB) =>
            (dipoleDipole ZA ZB yhat x : ℂ) * ψAB x) ∧
          ⟪ψAB, Φ⟫_ℂ = 0 ∧
          ∃ χ : HAB.domain, χ.1 ∈ tensorSubspace ZA ZB WA WB ∧
            ⟪ψAB, χ.1⟫_ℂ = 0 ∧
            HAB χ - ((EA + EB : ℝ) : ℂ) • χ.1 = Φ ∧
            ⟪Φ, χ.1⟫_ℂ = (σ : ℂ)) ∧
      (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ y : Fin 3 → ℝ, R₀ ≤ dist3 y 0 →
        |E y - EA - EB + σ / dist3 y 0 ^ 6| ≤ C / dist3 y 0 ^ 7) ∧
      (∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ y : Fin 3 → ℝ, R₀ ≤ dist3 y 0 →
        ∃ D : (Fin 3 → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun y' => E y' - EA - EB) D y ∧
          ∀ a : Fin 3, |D (Pi.single a 1) - 6 * σ * y a / dist3 y 0 ^ 8| ≤ C / dist3 y 0 ^ 8)

end WantedExt.Chemistry.MolecularDynamics
