/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Domains.Chemistry.ElectronicStructure.FermionDensityMatrices

/-! # Klyachko's pure-state $N$-representability theorem (generalized Pauli constraints) -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- Klyachko's theorem, part 1. For $N = n + 1 \le d$, the set $\Sigma_{N, d}$ of decreasingly
ordered spectra of one-particle reduced density matrices of normalized pure $N$-fermion states
on $\mathbb C^d$ is convex, and there are finitely many pairs
$(\kappa, c) \in \mathbb Z^d \times \mathbb Z$ such that a decreasing
$\lambda \in \mathbb R^d$ lies in $\Sigma_{N, d}$ if and only if $\sum_i\lambda_i = N$ and
$\sum_i\kappa_i\lambda_i \ge c$ for each of them.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.2, Theorem 2 and the paragraph after its proof,
and §3.2.2; numbers from arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. The
source does not state that the coefficients can be taken to be integers. -/
public theorem_wanted klyachko_polytope (n d : ℕ) (hnd : n + 1 ≤ d) :
    Convex ℝ (pureStateSpectra n d) ∧
    ∃ F : Finset ((Fin d → ℤ) × ℤ), ∀ lam : Fin d → ℝ, Antitone lam →
      (lam ∈ pureStateSpectra n d ↔
        ∑ i, lam i = (n + 1 : ℕ) ∧ ∀ p ∈ F, (p.2 : ℝ) ≤ ∑ i, (p.1 i : ℝ) * lam i)

/-- Klyachko's theorem, part 2. For $N = n + 1 \le d$, a Hermitian complex $d \times d$ matrix
$\gamma$ is the one-particle reduced density matrix, normalized to trace $N$, of a normalized
pure $N$-fermion state if and only if some decreasingly ordered spectrum of $\gamma$ lies in
$\Sigma_{N, d}$.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.1, Proposition 1 and the paragraph after it,
which pose the problem for the spectrum of the one-particle density matrix; numbers from
arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. The source does not prove that
pure representability of $\gamma$ depends only on its spectrum. -/
public theorem_wanted klyachko_pure_representability (n d : ℕ) (hnd : n + 1 ≤ d)
    (γ : Matrix (Fin d) (Fin d) ℂ) (hγ : γ.IsHermitian) :
    (∃ Ψ, IsFermionPureState n d Ψ ∧ fermionOneRDM (pureDensityMatrix Ψ) = γ) ↔
      ∃ lam ∈ pureStateSpectra n d, IsOrderedSpectrum γ lam

/-- The Borland–Dennis case $N = 3$, $d = 6$ of Klyachko's theorem. A decreasing
$\lambda = (\lambda_1, \dots, \lambda_6)$ with $\sum_i\lambda_i = 3$ lies in $\Sigma_{3, 6}$ if
and only if $\lambda_1 + \lambda_6 = \lambda_2 + \lambda_5 = \lambda_3 + \lambda_4 = 1$ and
$\lambda_4 \le \lambda_5 + \lambda_6$; the indices here are one-based, those of the Lean
statement zero-based.

Source: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §1, Eq. (1); numbers from arXiv:0802.0918v1;
https://doi.org/10.1007/s00220-008-0552-z. R. E. Borland and K. Dennis, *The conditions on the
one-matrix for three-body fermion wavefunctions with one-rank equal to six*, Journal of Physics
B 5 (1972), 7–15, abstract (necessary and sufficient conditions for one-rank six);
https://doi.org/10.1088/0022-3700/5/1/009. -/
public theorem_wanted borland_dennis (lam : Fin 6 → ℝ) (hlam : Antitone lam)
    (hsum : ∑ i, lam i = 3) :
    lam ∈ pureStateSpectra 2 6 ↔
      lam 0 + lam 5 = 1 ∧ lam 1 + lam 4 = 1 ∧ lam 2 + lam 3 = 1 ∧ lam 3 ≤ lam 4 + lam 5

end WantedExt.Chemistry.ElectronicStructure
