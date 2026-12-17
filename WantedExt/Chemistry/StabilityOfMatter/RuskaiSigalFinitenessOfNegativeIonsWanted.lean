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

/-- **Ruskai–Sigal theorem.** Hartree atomic units. Fix $q \ge 1$ spin states and $K \ge 1$
nuclei with charges $Z_k > 0$ at pairwise distinct positions $R_k$. For $M \ge 1$ let $H_M$ be
the clamped-nuclei electronic Hamiltonian of $M$ electrons, nuclear repulsion included, on
smooth compactly supported functions antisymmetric under the joint exchange of the positions and
spin labels of two electrons, and $E_M = \inf \operatorname{spec} H_M$; $E_0$ is the nuclear
repulsion. The spectrum is the one defined by Weyl sequences of such functions. Then there is an
integer $N_c \ge 1$, depending on $q$, the charges and the positions, such that for every
$N \ge N_c$ the number $E_{N-1}$ is real, no point of the spectrum of $H_N$ lies below
$E_{N-1}$, and $E_N = E_{N-1}$.

Sources: M. B. Ruskai, Absence of discrete spectrum in highly negative ions, Comm. Math. Phys. 82
(1982), 457–469, abstract (one nucleus, bosonic particles), https://doi.org/10.1007/bf01961235;
M. B. Ruskai, Absence of discrete spectrum in highly negative ions, II. Extension to fermions,
Comm. Math. Phys. 85 (1982), 325–327, abstract (one nucleus, electrons),
https://doi.org/10.1007/bf01254463; I. M. Sigal, Geometric methods in the quantum many-body
problem. Nonexistence of very negative ions, Comm. Math. Phys. 85 (1982), 309–324, abstract,
https://doi.org/10.1007/bf01254462; E. H. Lieb, Bound on the maximum negative ionization of
atoms and molecules, Phys. Rev. A 29 (1984), 3018–3028, abstract (the bound $N_c < 2Z + K$ for
molecules), https://doi.org/10.1103/physreva.29.3018; P. T. Nam, The ionization problem, EMS
Newsletter 118 (December 2020), 22–27, §2, https://doi.org/10.4171/news/118/6. Ruskai's and
Sigal's abstracts treat one nucleus; Ruskai's first abstract says that her results extend to
molecules. -/
public theorem_wanted ruskaiSigal_finitenessOfNegativeIons :
    ∀ (q K : ℕ) (Z : Fin K → ℝ) (R : Fin K → Fin 3 → ℝ), 1 ≤ q → 1 ≤ K →
      (∀ k, 0 < Z k) → Function.Injective R →
      ∃ Nc : ℕ, 1 ≤ Nc ∧ ∀ N : ℕ, Nc ≤ N →
        ∃ Eprev : ℝ, IsElectronicGroundEnergy .fermionic (N - 1) q Z R Eprev ∧
          (∀ E : ℝ, E < Eprev → ¬ InSpectrum (electronicAdmissible (n := N) (q := q) .fermionic)
            (electronicAction Z R) E) ∧
          IsElectronicGroundEnergy .fermionic N q Z R Eprev

end WantedExt.Chemistry.StabilityOfMatter
