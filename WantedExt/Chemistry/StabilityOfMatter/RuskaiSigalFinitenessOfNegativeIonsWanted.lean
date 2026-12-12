/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.StabilityOfMatter.CoulombHamiltonian

/-! # Ruskai–Sigal finiteness of negative ions -/

@[expose] public section

namespace WantedExt.Chemistry.StabilityOfMatter

open Domains.Chemistry.StabilityOfMatter

/-- **Ruskai–Sigal.** Hartree units; `q ≥ 1`, `K ≥ 1` nuclei with `Zₖ > 0` at distinct `Rₖ`;
`H_M` on antisymmetric functions, `E_0 = U`. There is `N_c < ∞` (depending on `q`, `Z`, `R`)
such that for all `N ≥ N_c`, `spec(H_N) ∩ (-∞, E_{N-1}) = ∅`, equivalently `E_N = E_{N-1}`.

Sources: M. B. Ruskai, Absence of discrete spectrum in highly negative ions, Comm. Math. Phys.
82 (1982), 457–469, https://doi.org/10.1007/bf01961235; I. M. Sigal, Geometric methods in the
quantum many-body problem. Nonexistence of very negative ions, Comm. Math. Phys. 85 (1982),
309–324, https://doi.org/10.1007/bf01254462. -/
public theorem_wanted ruskaiSigal_finitenessOfNegativeIons :
    ∀ (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ q → 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R →
      ∃ Nc : ℕ, 1 ≤ Nc ∧ ∀ N : ℕ, Nc ≤ N →
        ∃ Eprev : ℝ, IsElectronicGroundEnergy .fermionic (N - 1) q Z R Eprev ∧
          (∀ E : ℝ, E < Eprev → ¬ InSpectrum (electronicAdmissible (n := N) (q := q) .fermionic)
            (electronicAction Z R) E) ∧
          IsElectronicGroundEnergy .fermionic N q Z R Eprev

end WantedExt.Chemistry.StabilityOfMatter
