/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

/-!
# Heilbronner's Möbius–Hückel aromaticity rule

The Hückel matrices of an $N$-membered ring with all bonds of sign $1$ (Hückel) and with one bond
of sign $-1$ (Möbius) have explicit spectra, and a closed shell of $q$ electrons occurs for
$q \equiv 2 \pmod 4$ in the Hückel ring and for $q \equiv 0 \pmod 4$ in the Möbius ring.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Polynomial

/-- **Closed shell.** For $q$ electrons in orbitals $0, \dots, N - 1$ with energies
$\varepsilon_i$: $q$ is even and some set $O$ of exactly $q/2$ orbitals has
$\varepsilon_i < \varepsilon_j$ for all $i \in O$ and $j \notin O$. Filling the orbitals in order
of increasing energy, two electrons in each, then fills every energy level completely or leaves it
empty; $O$ is empty for $q = 0$ and contains all orbitals for $q = 2N$.

Source: derived here. -/
def IsAufbauClosedShell {N : ℕ} (ε : Fin N → ℝ) (q : ℕ) : Prop :=
  Even q ∧ ∃ O : Finset (Fin N), 2 * O.card = q ∧ ∀ i ∈ O, ∀ j ∉ O, ε i < ε j

/-- **Spectra of the Hückel and Möbius rings.** Let $N \ge 3$ and let $\alpha$ and $\beta$ be real.
Number the atoms of an $N$-membered ring $0, \dots, N - 1$, let $A_H$ be its adjacency matrix
with every bond of sign $1$, and let $A_M$ be the signed adjacency matrix with the bond from atom
$N - 1$ to atom $0$ of sign $-1$ and every other bond of sign $1$. Then the characteristic
polynomial of $\alpha I + \beta A_H$ is $\prod_{k=0}^{N-1} (X - \alpha - 2\beta\cos(2\pi k/N))$
and that of $\alpha I + \beta A_M$ is
$\prod_{k=0}^{N-1} (X - \alpha - 2\beta\cos((2k + 1)\pi/N))$. Moreover, for any bond signs
$\sigma_0, \dots, \sigma_{N-1} \in \{1, -1\}$, with signed adjacency matrix $A_\sigma$, there is a
diagonal matrix $D$ with diagonal entries in $\{1, -1\}$ such that $D A_\sigma D$ equals $A_M$ if
$\prod_k \sigma_k = -1$ and $A_H$ otherwise.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
public theorem_wanted huckel_mobius_spectrum (N : ℕ) (α β : ℝ) :
    3 ≤ N →
      (α • (1 : Matrix (Fin N) (Fin N) ℝ) + β • signedRingAdj N (huckelRingSign N)).charpoly =
          ∏ k : Fin N, (X - C (huckelRingEnergy α β N k)) ∧
        (α • (1 : Matrix (Fin N) (Fin N) ℝ) + β • signedRingAdj N (mobiusRingSign N)).charpoly =
          ∏ k : Fin N, (X - C (mobiusRingEnergy α β N k)) ∧
        ∀ σ : Fin N → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) →
          ∃ d : Fin N → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧
            Matrix.diagonal d * signedRingAdj N σ * Matrix.diagonal d =
              signedRingAdj N (if ∏ k, σ k = -1 then mobiusRingSign N else huckelRingSign N)

/-- **Heilbronner's Möbius–Hückel rule.** Let $N \ge 3$, let $\alpha$ be real and $\beta < 0$, and
let $\varepsilon^H_k = \alpha + 2\beta\cos(2\pi k/N)$ and
$\varepsilon^M_k = \alpha + 2\beta\cos((2k + 1)\pi/N)$ for $k = 0, \dots, N - 1$ be the orbital
energies of the Hückel and the Möbius ring. Call energies $\varepsilon$ closed-shell for $q$
electrons when $q$ is even and some set of exactly $q/2$ orbitals has energies strictly below
those of all the other orbitals. Then:

* for $0 \le q \le 2N$, the Hückel energies are closed-shell for $q$ electrons if and only if
  $q = 0$, $q = 2N$ or $q \equiv 2 \pmod 4$, and the Möbius energies if and only if $q = 0$,
  $q = 2N$ or $q \equiv 0 \pmod 4$;
* some $\varepsilon^H_k$ equals $\alpha$ (a nonbonding level) if and only if $N \equiv 0 \pmod 4$,
  and then exactly two do; some $\varepsilon^M_k$ equals $\alpha$ if and only if
  $N \equiv 2 \pmod 4$, and then exactly two do;
* if $N \equiv 2 \pmod 4$, the Hückel energies are closed-shell for $N$ electrons, the Möbius
  energies are not, and exactly $N/2 - 1$ of the Möbius energies are below $\alpha$;
* if $N \equiv 0 \pmod 4$, the same holds with the Hückel and the Möbius ring exchanged;
* if $N$ is odd, neither ring is closed-shell for $N$ electrons.

Source: E. Heilbronner, [*Hückel molecular orbitals of Möbius-type conformations of annulenes*, Tetrahedron Lett. 5(29) (1964) 1923–1928](https://doi.org/10.1016/s0040-4039(01)89474-0) (not read; unverified). -/
public theorem_wanted heilbronner_mobius_huckel_rule (N : ℕ) (α β : ℝ) :
    3 ≤ N → β < 0 →
      (∀ q : ℕ, q ≤ 2 * N →
        (IsAufbauClosedShell (huckelRingEnergy α β N) q ↔ q = 0 ∨ q = 2 * N ∨ q % 4 = 2) ∧
        (IsAufbauClosedShell (mobiusRingEnergy α β N) q ↔ q = 0 ∨ q = 2 * N ∨ q % 4 = 0)) ∧
      ((∃ k, huckelRingEnergy α β N k = α) ↔ N % 4 = 0) ∧
      (N % 4 = 0 → (Finset.univ.filter fun k => huckelRingEnergy α β N k = α).card = 2) ∧
      ((∃ k, mobiusRingEnergy α β N k = α) ↔ N % 4 = 2) ∧
      (N % 4 = 2 → (Finset.univ.filter fun k => mobiusRingEnergy α β N k = α).card = 2) ∧
      (N % 4 = 2 →
        IsAufbauClosedShell (huckelRingEnergy α β N) N ∧
        ¬ IsAufbauClosedShell (mobiusRingEnergy α β N) N ∧
        (Finset.univ.filter fun k => mobiusRingEnergy α β N k < α).card = N / 2 - 1) ∧
      (N % 4 = 0 →
        IsAufbauClosedShell (mobiusRingEnergy α β N) N ∧
        ¬ IsAufbauClosedShell (huckelRingEnergy α β N) N ∧
        (Finset.univ.filter fun k => huckelRingEnergy α β N k < α).card = N / 2 - 1) ∧
      (N % 2 = 1 →
        ¬ IsAufbauClosedShell (huckelRingEnergy α β N) N ∧
        ¬ IsAufbauClosedShell (mobiusRingEnergy α β N) N)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
