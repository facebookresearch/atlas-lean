/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Lieb–Simon existence theorem for Hartree–Fock ground states -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory
open scoped ComplexConjugate

/-- The sesquilinear form `⟨ψ, F_γ χ⟩` of the Fock operator
`F_γ = -½ Δ - V + ρ * |·|⁻¹ - K_γ`, `(K_γ f)(x) = ∫ γ(x, y) f(y) / |x - y| dy`, built from the
orbitals `φ` (density `ρ`, kernel `γ`), between a compactly supported `C¹` spinor `ψ` and an
`H¹` spinor `χ` with weak gradient `Gχ`; the kinetic part is `½ ∫ conj(∇ψ) · ∇χ`. -/
def fockForm {q N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (φ : Fin N → Fin q → Position → ℂ) (ψ χ : Fin q → Position → ℂ)
    (Gχ : Fin q → Fin 3 → Position → ℂ) : ℂ :=
  (∑ s, ∫ x, ((1 / 2 : ℂ) * ∑ a, conj (fderiv ℝ (ψ s) x (coordinateDirection a)) * Gχ s a x +
    ((-nuclearPotential Z R x + ∫ y, orbitalDensity φ y / dist x y : ℝ) : ℂ) *
      (conj (ψ s x) * χ s x))) -
    ∑ s, ∑ s', ∫ x, ∫ y, conj (ψ s x) * orbitalKernel φ x y s s' * χ s' y / (dist x y : ℂ)

/-- The weak Hartree–Fock equation `F_γ χ = ε χ`: `⟨ψ, F_γ χ⟩ = ε ⟨ψ, χ⟩` for every compactly
supported `C¹` spinor test function `ψ`. -/
def IsFockEigenfunction {q N K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (φ : Fin N → Fin q → Position → ℂ) (χ : Fin q → Position → ℂ)
    (Gχ : Fin q → Fin 3 → Position → ℂ) (ε : ℝ) : Prop :=
  ∀ ψ : Fin q → Position → ℂ, (∀ s, ContDiff ℝ 1 (ψ s)) → (∀ s, HasCompactSupport (ψ s)) →
    fockForm Z R φ ψ χ Gχ = (ε : ℂ) * ∑ s, ∫ x, conj (ψ s x) * χ s x

/-- The Lieb–Simon existence theorem. Hartree atomic units (kinetic energy `-½ Δ`), `q ≥ 1`
spin states, `K ≥ 1` nuclei with charges `Zₖ > 0` at distinct `Rₖ`, `Z = ∑ₖ Zₖ`. If
`N < Z + 1`, the Hartree–Fock energy `E^HF(N)` is attained by an orthonormal `N`-tuple of
orbitals in `H¹(ℝ³; ℂ^q)`. Moreover every minimizer can be rotated by a unitary `N × N` matrix
within its span (which leaves `γ` and the energy unchanged) so that the rotated orbitals solve
the Hartree–Fock equations `F_γ φᵢ = εᵢ φᵢ` with negative orbital energies `εᵢ < 0`.

Sources: E. H. Lieb and B. Simon, *The Hartree-Fock theory for Coulomb systems*,
Communications in Mathematical Physics 53 (1977), no. 3, 185–194,
https://doi.org/10.1007/bf01609845. -/
public theorem_wanted lieb_simon_hartree_fock_existence (q : ℕ) (hq : 1 ≤ q) (N : ℕ)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position)
    (hR : Function.Injective R) (hN : (N : ℝ) < ∑ k, Z k + 1) :
    (∃ φ G, IsHartreeFockMinimizer q N Z R φ G) ∧
    ∀ φ G, IsHartreeFockMinimizer q N Z R φ G →
      ∃ U ∈ Matrix.unitaryGroup (Fin N) ℂ, ∃ ε : Fin N → ℝ,
        IsHartreeFockMinimizer q N Z R (fun i s x => ∑ j, U i j * φ j s x)
          (fun i s a x => ∑ j, U i j * G j s a x) ∧
        (∀ i, ε i < 0) ∧
        ∀ i, IsFockEigenfunction Z R φ (fun s x => ∑ j, U i j * φ j s x)
          (fun s a x => ∑ j, U i j * G j s a x) (ε i)

end WantedExt.Chemistry.ElectronicStructure
