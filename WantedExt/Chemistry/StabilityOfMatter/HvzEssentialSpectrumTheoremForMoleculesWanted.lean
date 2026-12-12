/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # HVZ theorem for molecular Hamiltonians -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **HVZ theorem.** Hartree units; `q ≥ 1`, `K ≥ 1` nuclei with `Zₖ > 0` at distinct `Rₖ`; `H_M`
the clamped-nuclei Hamiltonian with nuclear repulsion `U` on antisymmetric functions,
`E_M = inf spec H_M`, `E_0 = U`. For `N ≥ 1`: `σ_ess(H_N) = [E_{N-1}, ∞)`, `E_N ≤ E_{N-1}`, and
every spectral point below `E_{N-1}` is an isolated eigenvalue of finite multiplicity.

Sources: W. Hunziker, On the spectra of Schrödinger multiparticle Hamiltonians, Helv. Phys. Acta
39 (1966), 451–462; P. D. Hislop and I. M. Sigal, Introduction to Spectral Theory, Springer,
1996, https://doi.org/10.1007/978-1-4612-0741-2. -/
public theorem_wanted hvz_essentialSpectrum :
    ∀ (N q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ q → 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R →
      ∃ Eprev EN : ℝ, IsElectronicGroundEnergy .fermionic (N - 1) q Z R Eprev ∧
        IsElectronicGroundEnergy .fermionic N q Z R EN ∧
        {E : ℝ | InEssentialSpectrum (electronicAdmissible (n := N) (q := q) .fermionic)
          (electronicAction Z R) E} = Set.Ici Eprev ∧
        EN ≤ Eprev ∧
        ∀ E : ℝ, E < Eprev →
          InSpectrum (electronicAdmissible (n := N) (q := q) .fermionic) (electronicAction Z R) E →
          (∃ f : WaveSpace N q,
            IsEigenpair (electronicAdmissible .fermionic) (electronicAction Z R) f E) ∧
          (¬ ∃ g : ℕ → WaveSpace N q, Orthonormal ℂ g ∧
            ∀ k, IsEigenpair (electronicAdmissible .fermionic) (electronicAction Z R) (g k) E) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ E' : ℝ, InSpectrum (electronicAdmissible (n := N) (q := q)
            .fermionic) (electronicAction Z R) E' → |E' - E| < δ → E' = E

end WantedExt.Chemistry.StabilityOfMatter
