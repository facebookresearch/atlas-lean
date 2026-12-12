/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Lieb's variational principle for Hartree–Fock theory -/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

open MeasureTheory
open scoped ComplexConjugate

/-- Spectral data of an admissible one-particle density matrix
`γ = ∑ⱼ wⱼ |fⱼ⟩⟨fⱼ|` on `L²(ℝ³; ℂ^q)`: an orthonormal family `fⱼ ∈ H¹(ℝ³; ℂ^q)` (weak
gradients `G j`), eigenvalues `0 ≤ wⱼ ≤ 1` with `tr γ = ∑ⱼ wⱼ = N`, and finite kinetic energy
`tr(-Δ γ) = ∑ⱼ wⱼ ‖∇fⱼ‖² < ∞`. By the spectral theorem every trace-class `0 ≤ γ ≤ 1` with
`tr γ = N` and `tr(-Δγ) < ∞` has such a representation (finite rank: `wⱼ = 0` eventually). -/
def IsAdmissibleDensityMatrix (q N : ℕ) (w : ℕ → ℝ) (f : ℕ → Fin q → Position → ℂ)
    (G : ℕ → Fin q → Fin 3 → Position → ℂ) : Prop :=
  (∀ j s, HasWeakL2Derivatives coordinateDirection (f j s) (G j s)) ∧
    (∀ i j, ∑ s, ∫ x, conj (f i s x) * f j s x = if i = j then 1 else 0) ∧
    (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧ HasSum w (N : ℝ) ∧
    Summable (fun j => w j * ∑ s, ∑ a, ∫ x, ‖G j s a x‖ ^ 2)

/-- The density `ρ_γ(x) = ∑ⱼ wⱼ ∑ₛ |fⱼ(x, s)|²` of `γ = ∑ⱼ wⱼ |fⱼ⟩⟨fⱼ|`. -/
def densityMatrixDensity {q : ℕ} (w : ℕ → ℝ) (f : ℕ → Fin q → Position → ℂ) (x : Position) :
    ℝ :=
  ∑' j, w j * ∑ s, ‖f j s x‖ ^ 2

/-- The kernel `γ(x, y)_{s s'} = ∑ⱼ wⱼ fⱼ(x, s) conj(fⱼ(y, s'))`. -/
def densityMatrixKernel {q : ℕ} (w : ℕ → ℝ) (f : ℕ → Fin q → Position → ℂ) (x y : Position)
    (s s' : Fin q) : ℂ :=
  ∑' j, (w j : ℂ) * f j s x * conj (f j s' y)

/-- The extended Hartree–Fock functional
`𝓔^HF(γ) = tr((-½ Δ - V) γ) + ½ ∬ (ρ_γ(x)ρ_γ(y) - tr|γ(x,y)|²) / |x - y| + U`. -/
def extendedHartreeFockFunctional {q K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position)
    (w : ℕ → ℝ) (f : ℕ → Fin q → Position → ℂ) (G : ℕ → Fin q → Fin 3 → Position → ℂ) : ℝ :=
  (∑' j, w j * ∑ s, ∫ x, (1 / 2) * ∑ a, ‖G j s a x‖ ^ 2) -
    ∫ x, nuclearPotential Z R x * densityMatrixDensity w f x +
    (1 / 2) * (∫ x, ∫ y, (densityMatrixDensity w f x * densityMatrixDensity w f y -
      ∑ s, ∑ s', ‖densityMatrixKernel w f x y s s'‖ ^ 2) / dist x y) + nuclearRepulsion Z R

/-- The infimum of the extended Hartree–Fock functional over admissible density matrices
`0 ≤ γ ≤ 1`, `tr γ = N`. -/
def extendedHartreeFockEnergy (q N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (R : Fin K → Position) : ℝ :=
  sInf {E : ℝ | ∃ w f G, IsAdmissibleDensityMatrix q N w f G ∧
    E = extendedHartreeFockFunctional Z R w f G}

/-- Lieb's variational principle. Hartree atomic units (kinetic energy `-½ Δ`), `q ≥ 1` spin
states, `K ≥ 1` nuclei with charges `Zₖ > 0` at distinct `Rₖ`, `N ≥ 1`. For every admissible
`γ` (`0 ≤ γ ≤ 1`, `tr γ = N`, `tr(-Δγ) < ∞`) there is a rank-`N` orthogonal projection, i.e.
an orthonormal `N`-tuple of orbitals (a Slater determinant), with `𝓔^HF(P) ≤ 𝓔^HF(γ)`.
Consequently the Slater-determinant infimum `E^HF(N)` equals the infimum over admissible `γ`,
and both are at least `inf spec H_N` on `L²_as((ℝ³ × {1, …, q})ᴺ)`.

Sources: E. H. Lieb, *Variational Principle for Many-Fermion Systems*, Physical Review Letters
46 (1981), no. 7, 457–459, https://doi.org/10.1103/physrevlett.46.457. -/
public theorem_wanted lieb_variational_principle (q : ℕ) (hq : 1 ≤ q) (N : ℕ) (hN : 1 ≤ N)
    (K : ℕ) (hK : 1 ≤ K) (Z : Fin K → ℝ) (hZ : ∀ k, 0 < Z k) (R : Fin K → Position)
    (hR : Function.Injective R) :
    (∀ w f G, IsAdmissibleDensityMatrix q N w f G →
      ∃ φ Gφ, IsOrthonormalOrbitals q N φ Gφ ∧
        hartreeFockFunctional Z R φ Gφ ≤ extendedHartreeFockFunctional Z R w f G) ∧
    hartreeFockEnergy q N Z R = extendedHartreeFockEnergy q N Z R ∧
    clampedNucleiEnergy q N Z R ≤ hartreeFockEnergy q N Z R

end WantedExt.Chemistry.ElectronicStructure
