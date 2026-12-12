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

/-! # Heilbronner's Möbius–Hückel `4m` aromaticity theorem -/

@[expose] public section

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Polynomial

/-- The signed adjacency matrix of an `N`-membered ring `0 — 1 — ⋯ — (N - 1) — 0` (atoms `1, …, N`
of the source renumbered `0, …, N - 1`) in which the bond from atom `k` to atom `k + 1 (mod N)`
carries the overlap sign `σ k`; all non-bonded entries are `0`. For `N ≥ 3` the two cases of the
definition are exclusive.

Source: E. Heilbronner, *Hückel molecular orbitals of Möbius-type conformations of annulenes*,
Tetrahedron Lett. 5(29) (1964) 1923–1928, https://doi.org/10.1016/s0040-4039(01)89474-0. -/
def signedRingAdj (N : ℕ) (σ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r s =>
    if s.val = (r.val + 1) % N then σ r else if r.val = (s.val + 1) % N then σ s else 0

/-- The bond signs of the Hückel annulene: every bond has sign `+1`.

Source: Heilbronner, Tetrahedron Lett. 5(29) (1964) 1923–1928,
https://doi.org/10.1016/s0040-4039(01)89474-0. -/
def huckelRingSign (N : ℕ) : Fin N → ℝ := fun _ => 1

/-- The bond signs of the Möbius annulene: the bond between atoms `N - 1` and `0` (atoms `N` and
`1` of the source) has inverted sign `-1`, all others `+1`.

Source: Heilbronner, Tetrahedron Lett. 5(29) (1964) 1923–1928,
https://doi.org/10.1016/s0040-4039(01)89474-0. -/
def mobiusRingSign (N : ℕ) : Fin N → ℝ := fun k => if k.val = N - 1 then -1 else 1

/-- The Hückel annulene orbital energies `ε_k^H = α + 2 β cos (2 π k / N)`, `k = 0, …, N - 1`.

Source: Heilbronner, Tetrahedron Lett. 5(29) (1964) 1923–1928,
https://doi.org/10.1016/s0040-4039(01)89474-0. -/
noncomputable def huckelRingEnergy (α β : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ))

/-- The Möbius annulene orbital energies `ε_k^M = α + 2 β cos ((2 k + 1) π / N)`,
`k = 0, …, N - 1`.

Source: Heilbronner, Tetrahedron Lett. 5(29) (1964) 1923–1928,
https://doi.org/10.1016/s0040-4039(01)89474-0. -/
noncomputable def mobiusRingEnergy (α β : ℝ) (N : ℕ) (k : Fin N) : ℝ :=
  α + 2 * β * Real.cos ((2 * (k.val : ℝ) + 1) * Real.pi / (N : ℝ))

/-- Aufbau closed shell for `q` electrons in orbitals with energies `ε`: filling the orbitals in
increasing energy, two electrons per orbital, leaves every energy level (set of orbitals of equal
energy) completely filled or empty. Equivalently `q` is even and some set `O` of `q / 2` orbitals
lies strictly below all the others (`O = ∅` for `q = 0`, all orbitals for `q = 2 N`).

Source: Heilbronner, Tetrahedron Lett. 5(29) (1964) 1923–1928,
https://doi.org/10.1016/s0040-4039(01)89474-0. -/
def IsAufbauClosedShell {N : ℕ} (ε : Fin N → ℝ) (q : ℕ) : Prop :=
  Even q ∧ ∃ O : Finset (Fin N), 2 * O.card = q ∧ ∀ i ∈ O, ∀ j ∉ O, ε i < ε j

/-- **Hückel and Möbius annulene spectra and sign switching.** For `N ≥ 3` and real `α`, `β`, the
Hückel matrix `α I + β A` of the Hückel annulene has characteristic polynomial
`∏_k (X - ε_k^H)` and that of the Möbius annulene (one sign-inverted bond) `∏_k (X - ε_k^M)`, so
these are the orbital energies with multiplicity. Any choice of bond signs `±1` is similar, by a
diagonal `±1` matrix `D` (`D A D`), to the Möbius ring if an odd number of bonds is inverted
(product of the signs `-1`) and to the Hückel ring otherwise.

Sources: E. Heilbronner, *Hückel molecular orbitals of Möbius-type conformations of annulenes*,
Tetrahedron Lett. 5(29) (1964) 1923–1928, https://doi.org/10.1016/s0040-4039(01)89474-0; Ivan
Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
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

/-- **Heilbronner's Möbius–Hückel `4m` rule.** Let `N ≥ 3`, `α` real, `β < 0`, and
`0 ≤ q ≤ 2 N` electrons filled in increasing energy, two per orbital.

* The Hückel ring is closed-shell iff `q ∈ {0, 2 N}` or `q ≡ 2 (mod 4)`; the Möbius ring iff
  `q ∈ {0, 2 N}` or `q ≡ 0 (mod 4)`.
* The Hückel ring has a nonbonding level (`ε = α`) iff `N ≡ 0 (mod 4)`, the Möbius ring iff
  `N ≡ 2 (mod 4)`; such a level is doubly degenerate.
* For `q = N`: if `N ≡ 2 (mod 4)` the Hückel ring is closed-shell, while the Möbius ring is not,
  with `N / 2 - 1` orbitals below `α` (doubly occupied) and its last two electrons in the doubly
  degenerate nonbonding pair; if `N ≡ 0 (mod 4)` the roles are reversed; for odd `N` neither ring
  is closed-shell.

Sources: Heilbronner, Tetrahedron Lett. 5(29) (1964) 1923–1928,
https://doi.org/10.1016/s0040-4039(01)89474-0; Gutman and Polansky, *Mathematical Concepts in
Organic Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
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
