/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Zhislin's theorem on infinitely many bound states -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Zhislin's theorem.** Hartree units; `q ≥ 1`, `K ≥ 1` nuclei with real charges `Zₖ > 0` at
distinct `Rₖ`, `Z_tot = ∑ₖ Zₖ`; `H_N` the clamped-nuclei Hamiltonian (nuclear repulsion
included) on antisymmetric functions. If `N ≥ 1` and `N < Z_tot + 1`, then `H_N` has infinitely
many eigenvalues counted with multiplicity (an infinite orthonormal family of eigenvectors)
below `E_{N-1} = inf σ_ess(H_N)`; in particular `E_N < E_{N-1}` and `E_N` is an eigenvalue.

Sources: G. M. Zhislin, A study of the spectrum of the Schrödinger operator for a system of
several particles, Trudy Moskov. Mat. Obšč. 9 (1960), 81–120; P. D. Hislop and I. M. Sigal,
Introduction to Spectral Theory, Springer, 1996, https://doi.org/10.1007/978-1-4612-0741-2. -/
public theorem_wanted zhislin_infinitelyManyBoundStates :
    ∀ (N q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ q → 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R → (N : ℝ) < ∑ k, Z k + 1 →
      ∃ Eprev : ℝ, IsElectronicGroundEnergy .fermionic (N - 1) q Z R Eprev ∧
        (∃ (g : ℕ → WaveSpace N q) (lam : ℕ → ℝ), Orthonormal ℂ g ∧ ∀ k, lam k < Eprev ∧
          IsEigenpair (electronicAdmissible .fermionic) (electronicAction Z R) (g k) (lam k)) ∧
        ∃ EN : ℝ, IsElectronicGroundEnergy .fermionic N q Z R EN ∧ EN < Eprev ∧
          ∃ f : WaveSpace N q,
            IsEigenpair (electronicAdmissible .fermionic) (electronicAction Z R) f EN

end WantedExt.Chemistry.StabilityOfMatter
