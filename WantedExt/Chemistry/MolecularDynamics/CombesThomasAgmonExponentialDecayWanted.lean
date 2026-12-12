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
# Agmon–Combes–Thomas exponential decay of molecular bound states

An eigenfunction of a molecular electronic Hamiltonian whose eigenvalue `E` lies below the
bottom `Σ` of the essential spectrum decays exponentially: `e^{α|x|} ψ ∈ L²` for every
`0 ≤ α < √(2(Σ - E))`, in atomic units.

## Conventions

* Atomic units; `H = ∑ᵢ (-½ Δ_{xᵢ} - ∑_A Z_A / |xᵢ - R_A|) + ∑_{i<j} 1 / |xᵢ - xⱼ|` is the
  self-adjoint realization (`IsSchrodingerOperator`) on `L²(ℝ^{3N})`; by the Kato–Rellich theorem
  it is self-adjoint on `H²(ℝ^{3N})` and smooth functions of bounded support form a core.
* `|x|` is the Euclidean norm `configNorm` on `ℝ^{3N}`.
* `Σ` is the greatest lower bound of the essential spectrum (`relEssentialSpectrum`); by the HVZ
  theorem it equals the ground-state energy of the system with `N - 1` electrons, which is not
  used in the statement.
* The second statement is the version with spin on antisymmetric wavefunctions, with `Σ` the
  bottom of the essential spectrum of the restriction to the antisymmetric subspace. Other
  permutation-symmetry subspaces are not formalized here.

## Sources

* J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
  Schrödinger operators*, Communications in Mathematical Physics 34 (1973) 251–270,
  https://doi.org/10.1007/bf01646473.
* P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory*, Applied Mathematical Sciences,
  Springer, 1996, https://doi.org/10.1007/978-1-4612-0741-2.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open Domains.Chemistry.MolecularDynamics

open MeasureTheory

/-- **Combes–Thomas exponential decay.** Fix `N ≥ 1` electrons and `K` clamped nuclei of charges
`Z_A > 0` at `R_A`, and let `H` be the clamped-nuclei Hamiltonian on `L²(ℝ^{3N})` with `Σ` the
bottom of its essential spectrum. If `Hψ = Eψ` with `ψ ∈ dom H`, `ψ ≠ 0` and `E < Σ`, then
`e^{α|x|} ψ ∈ L²(ℝ^{3N})` for every `0 ≤ α < √(2(Σ - E))`. Nothing is claimed for eigenvalues
embedded in `[Σ, ∞)`.

Sources: J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
Schrödinger operators*, Communications in Mathematical Physics 34 (1973) 251–270,
https://doi.org/10.1007/bf01646473; P. D. Hislop and I. M. Sigal, *Introduction to Spectral
Theory*, Springer, 1996, https://doi.org/10.1007/978-1-4612-0741-2. -/
public theorem_wanted combes_thomas_exponential_decay (N K : ℕ) (hN : 1 ≤ N)
    (Z : Fin K → ℝ) (hZ : ∀ A, 0 < Z A) (R : Fin K → Fin 3 → ℝ)
    (H : Lp ℂ 2 (volume : Measure (ElectronConfig N)) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (ElectronConfig N)))
    (hH : IsSchrodingerOperator (electronicPotential Z R) H)
    (Sig : ℝ) (hSig : IsGLB (relEssentialSpectrum H ⊤) Sig)
    (E : ℝ) (hE : E < Sig) (ψ : H.domain) (hψ0 : ψ.1 ≠ 0)
    (hψ : H ψ = (E : ℂ) • ψ.1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * (Sig - E))) :
    MemLp (fun x => (Real.exp (α * configNorm x) : ℂ) * ψ.1 x) 2 volume

/-- **Combes–Thomas exponential decay with spin, on antisymmetric wavefunctions.** The same
conclusion for the clamped-nuclei Hamiltonian on `L²((ℝ³ × {↑, ↓})^N)` (identity on spin) and
an antisymmetric eigenvector with eigenvalue below the bottom `Σ` of the essential spectrum
relative to the antisymmetric subspace.

Sources: J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle
Schrödinger operators*, Communications in Mathematical Physics 34 (1973) 251–270,
https://doi.org/10.1007/bf01646473; P. D. Hislop and I. M. Sigal, *Introduction to Spectral
Theory*, Springer, 1996, https://doi.org/10.1007/978-1-4612-0741-2. -/
public theorem_wanted combes_thomas_exponential_decay_antisymmetric (N K : ℕ) (hN : 1 ≤ N)
    (Z : Fin K → ℝ) (hZ : ∀ A, 0 < Z A) (R : Fin K → Fin 3 → ℝ)
    (W : Submodule ℂ (Lp ℂ 2 (spinMeasure N))) (hW : ∀ ψ, ψ ∈ W ↔ IsAntisymmetric ψ)
    (H : Lp ℂ 2 (spinMeasure N) →ₗ.[ℂ] Lp ℂ 2 (spinMeasure N))
    (hH : IsSpinSchrodingerOperator (electronicPotential Z R) H)
    (Sig : ℝ) (hSig : IsGLB (relEssentialSpectrum H W) Sig)
    (E : ℝ) (hE : E < Sig) (ψ : H.domain) (hψW : ψ.1 ∈ W)
    (hψ0 : ψ.1 ≠ 0)
    (hψ : H ψ = (E : ℂ) • ψ.1)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * (Sig - E))) :
    MemLp (fun z => (Real.exp (α * configNorm z.1) : ℂ) * ψ.1 z) 2
      (spinMeasure N)

end WantedExt.Chemistry.MolecularDynamics
