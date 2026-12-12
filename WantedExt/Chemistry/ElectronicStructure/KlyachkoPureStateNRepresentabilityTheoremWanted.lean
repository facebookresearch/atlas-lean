/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Klyachko's pure-state `N`-representability theorem (generalized Pauli constraints) -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure

/-- The set `Σ_{N,d} ⊂ ℝ^d`, `N = n + 1`, of decreasingly ordered spectra
`λ^↓(γ_Ψ) = (λ₀ ≥ ⋯ ≥ λ_{d-1})` of one-particle reduced density matrices `γ_Ψ` (normalized by
`tr γ_Ψ = N`) of normalized pure states `Ψ ∈ ⋀ᴺ ℂ^d`. -/
def pureStateSpectra (n d : ℕ) : Set (Fin d → ℝ) :=
  {lam | ∃ Ψ, IsFermionPureState n d Ψ ∧
    IsOrderedSpectrum (fermionOneRDM (pureDensityMatrix Ψ)) lam}

/-- Klyachko's theorem, part 1. For `1 ≤ N = n + 1 ≤ d`, `Σ_{N,d}` is a convex polytope: it is
convex, and there are finitely many `(κ, c) ∈ ℤ^d × ℤ` such that a decreasing `λ ∈ ℝ^d` lies in
`Σ_{N,d}` if and only if `∑ᵢ λᵢ = N` and `∑ᵢ κᵢ λᵢ ≥ c` for each of them.

Sources: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), no. 2, 287–322, https://doi.org/10.1007/s00220-008-0552-z. -/
public theorem_wanted klyachko_polytope (n d : ℕ) (hnd : n + 1 ≤ d) :
    Convex ℝ (pureStateSpectra n d) ∧
    ∃ F : Finset ((Fin d → ℤ) × ℤ), ∀ lam : Fin d → ℝ, Antitone lam →
      (lam ∈ pureStateSpectra n d ↔
        ∑ i, lam i = (n + 1 : ℕ) ∧ ∀ p ∈ F, (p.2 : ℝ) ≤ ∑ i, (p.1 i : ℝ) * lam i)

/-- Klyachko's theorem, part 2. For `1 ≤ N = n + 1 ≤ d`, a Hermitian `γ` on `ℂ^d` is the
one-particle reduced density matrix of a pure `N`-fermion state if and only if its decreasingly
ordered spectrum lies in `Σ_{N,d}`.

Sources: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), no. 2, 287–322, https://doi.org/10.1007/s00220-008-0552-z. -/
public theorem_wanted klyachko_pure_representability (n d : ℕ) (hnd : n + 1 ≤ d)
    (γ : Matrix (Fin d) (Fin d) ℂ) (hγ : γ.IsHermitian) :
    (∃ Ψ, IsFermionPureState n d Ψ ∧ fermionOneRDM (pureDensityMatrix Ψ) = γ) ↔
      ∃ lam ∈ pureStateSpectra n d, IsOrderedSpectrum γ lam

/-- Klyachko's theorem, part 3 (Borland–Dennis case `N = 3`, `d = 6`). A decreasing `λ ∈ ℝ⁶`
with `∑ᵢ λᵢ = 3` lies in `Σ_{3,6}` if and only if `λ₁ + λ₆ = λ₂ + λ₅ = λ₃ + λ₄ = 1` and
`λ₄ ≤ λ₅ + λ₆` (one-based indices; the Lean indices are zero-based).

Sources: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), no. 2, 287–322, https://doi.org/10.1007/s00220-008-0552-z. -/
public theorem_wanted borland_dennis (lam : Fin 6 → ℝ) (hlam : Antitone lam)
    (hsum : ∑ i, lam i = 3) :
    lam ∈ pureStateSpectra 2 6 ↔
      lam 0 + lam 5 = 1 ∧ lam 1 + lam 4 = 1 ∧ lam 2 + lam 3 = 1 ∧ lam 3 ≤ lam 4 + lam 5

end WantedExt.Chemistry.ElectronicStructure
