/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Order
public import Domains.Chemistry.ElectronicStructure.ElectronicStructureModels

/-! # Coleman's ensemble `N`-representability theorem for one-particle density matrices -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure
open scoped ComplexOrder

/-- Coleman's theorem. Let `1 ≤ N = n + 1 ≤ d` and `𝔥 = ℂ^d`. A Hermitian `d × d` matrix `γ` is
the one-particle reduced density matrix `γ_Γ = N tr_{2,…,N} Γ` (normalized by `tr γ_Γ = N`) of
some `N`-fermion density matrix `Γ` on `⋀ᴺ ℂ^d` if and only if `0 ≤ γ ≤ 1` and `tr γ = N`.
Moreover, in that case one can write `γ = U diag(λ) U*` with `U` unitary and choose `Γ` as a
convex combination of at most `d` projections onto Slater determinants built from columns of
`U`, i.e. from eigenvectors of `γ`.

Sources: A. J. Coleman, *Structure of Fermion Density Matrices*, Reviews of Modern Physics 35
(1963), no. 3, 668–686, https://doi.org/10.1103/revmodphys.35.668. -/
public theorem_wanted coleman_ensemble_n_representability (n d : ℕ) (hnd : n + 1 ≤ d)
    (γ : Matrix (Fin d) (Fin d) ℂ) (hγ : γ.IsHermitian) :
    ((∃ Γ, IsFermionDensityMatrix n d Γ ∧ fermionOneRDM Γ = γ) ↔
      (γ.PosSemidef ∧ (1 - γ).PosSemidef ∧ γ.trace = ((n + 1 : ℕ) : ℂ))) ∧
    (γ.PosSemidef → (1 - γ).PosSemidef → γ.trace = ((n + 1 : ℕ) : ℂ) →
      ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ, ∃ lam : Fin d → ℝ,
        γ = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U ∧
        ∃ m : ℕ, m ≤ d ∧ ∃ (t : Fin m → ℝ) (c : Fin m → Fin (n + 1) → Fin d),
          (∀ α, 0 ≤ t α) ∧ ∑ α, t α = 1 ∧ (∀ α, Function.Injective (c α)) ∧
          IsFermionDensityMatrix n d
            (∑ α, (t α : ℂ) • pureDensityMatrix (slaterDeterminant U (c α))) ∧
          fermionOneRDM (∑ α, (t α : ℂ) • pureDensityMatrix (slaterDeterminant U (c α))) = γ)

end WantedExt.Chemistry.ElectronicStructure
