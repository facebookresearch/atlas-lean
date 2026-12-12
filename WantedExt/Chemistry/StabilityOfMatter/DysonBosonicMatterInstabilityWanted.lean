/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Dyson's `N^{7/5}` instability of bosonic matter -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Dyson's `N^{7/5}` law.** Units `ħ = e = 1`, all masses `1` (kinetic energy `-(1/2) Δ`).
`2N` spinless mobile particles, charges `+1` (the first `N`) and `-1` (the last `N`), all
Coulomb pairs, on functions symmetric under permutations within each charge species. There are
`0 < c ≤ C` and `N₀ ≥ 1` such that `E(N) = inf spec H_N` satisfies `-C N^{7/5} ≤ E(N)` for
`N ≥ 1` and `E(N) ≤ -c N^{7/5}` for `N ≥ N₀` (lower bound by Conlon–Lieb–Yau). Consequently
`E(N) / N → -∞`.

Sources: F. J. Dyson, Ground-State Energy of a Finite System of Charged Particles, J. Math.
Phys. 8 (1967), 1538–1545, https://doi.org/10.1063/1.1705389; J. G. Conlon, E. H. Lieb and
H.-T. Yau, The N^{7/5} law for charged bosons, Comm. Math. Phys. 116 (1988), 417–448,
https://doi.org/10.1007/bf01229202; E. H. Lieb and R. Seiringer, The Stability of Matter in
Quantum Mechanics, Cambridge University Press, 2009, https://doi.org/10.1017/cbo9780511819681. -/
public theorem_wanted dyson_bosonicMatter_instability :
    ∃ (c C : ℝ) (N₀ : ℕ), 0 < c ∧ c ≤ C ∧ 1 ≤ N₀ ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ E : ℝ, IsGroundStateEnergy
          (fun φ : SpinWaveFn (N + N) 1 => IsTestFunction φ ∧ IsExchangeSymmetric
            (Fin.append (fun _ : Fin N => true) (fun _ : Fin N => false)) (fun _ => false) φ)
          (coulombAction (fun _ => 1) (Fin.append (fun _ : Fin N => (1 : ℝ)) (fun _ => -1))
            (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Fin 3 → ℝ) 0) E ∧
        -C * (N : ℝ) ^ ((7 : ℝ) / 5) ≤ E ∧ (N₀ ≤ N → E ≤ -c * (N : ℝ) ^ ((7 : ℝ) / 5))

end WantedExt.Chemistry.StabilityOfMatter
