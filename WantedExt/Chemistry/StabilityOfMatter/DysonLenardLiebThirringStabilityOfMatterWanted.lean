/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Dyson–Lenard and Lieb–Thirring stability of matter -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Stability of matter.** In Hartree units, fix `q ≥ 1` spin states and `Z̄ > 0`. There is
`C = C(q, Z̄)` such that for all `N, K ≥ 1`, charges `0 < Zₖ ≤ Z̄` and distinct positions `Rₖ`,
the clamped-nuclei Hamiltonian `H_N(R)` (nuclear repulsion included) on antisymmetric functions
of positions and spins satisfies `⟨ψ, H_N ψ⟩ ≥ -C (N + K) ‖ψ‖²`, i.e. `E_N(R) ≥ -C (N + K)`
(smooth compactly supported functions form a form core). Second clause: the same bound for the
Hamiltonian with dynamic nuclei of arbitrary masses `Mₖ > 0`; no symmetry is imposed on the
nuclei, which covers every nuclear statistics. The nuclei also carry `q` spin labels; with no
symmetry imposed on them, this leaves the ground-state energy of the spin-independent
Hamiltonian unchanged.

Sources: F. J. Dyson and A. Lenard, Stability of Matter. I, J. Math. Phys. 8 (1967), 423–434,
https://doi.org/10.1063/1.1705209; E. H. Lieb and W. E. Thirring, Bound for the Kinetic Energy
of Fermions Which Proves the Stability of Matter, Phys. Rev. Lett. 35 (1975), 687–689,
https://doi.org/10.1103/physrevlett.35.687; E. H. Lieb and R. Seiringer, The Stability of Matter
in Quantum Mechanics, Cambridge University Press, 2009,
https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted dysonLenard_liebThirring_stabilityOfMatter :
    ∀ (q : ℕ) (Zbar : ℝ), 1 ≤ q → 0 < Zbar → ∃ C : ℝ,
      (∀ (N K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ N → 1 ≤ K →
        (∀ k, 0 < Z k ∧ Z k ≤ Zbar) → Function.Injective R →
        ∀ φ : SpinWaveFn N q, electronicAdmissible .fermionic φ →
          -C * ((N : ℝ) + K) * normSq φ ≤ energyExpectation (electronicAction Z R) φ) ∧
      (∀ (N K : ℕ) (Z M : Fin K → ℝ), 1 ≤ N → 1 ≤ K →
        (∀ k, 0 < Z k ∧ Z k ≤ Zbar) → (∀ k, 0 < M k) →
        ∀ φ : SpinWaveFn (N + K) q, IsTestFunction φ →
          IsExchangeSymmetric (Fin.append (fun _ : Fin N => (none : Option (Fin K)))
            (fun k => some k)) Option.isNone φ →
          -C * ((N : ℝ) + K) * normSq φ ≤ energyExpectation (moleculeAction N K M Z) φ)

end WantedExt.Chemistry.StabilityOfMatter
