/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Order
public import Domains.Chemistry.ElectronicStructure.FermionDensityMatrices

/-! # Coleman's ensemble $N$-representability theorem for one-particle density matrices -/

@[expose] public section

namespace WantedExt.Chemistry.ElectronicStructure

open Domains.Chemistry.ElectronicStructure
open scoped ComplexOrder

/-- Coleman's theorem. Let $N = n + 1 \le d$ and let $\gamma$ be a Hermitian complex
$d \times d$ matrix. Then:

1. $\gamma$ is the one-particle reduced density matrix, normalized to trace $N$, of some
   $N$-fermion density matrix on $(\mathbb C^d)^{\otimes N}$ if and only if $\gamma$ and
   $1 - \gamma$ are positive semidefinite and $\operatorname{tr}\gamma = N$;
2. in that case there are a unitary $U$ and real $\lambda_0, \dots, \lambda_{d-1}$ with
   $\gamma = U\operatorname{diag}(\lambda)U^*$, and weights $t_1, \dots, t_m \ge 0$ with
   $m \le d$ and $\sum_\alpha t_\alpha = 1$, together with injective maps
   $c_\alpha : \{0, \dots, n\} \to \{0, \dots, d - 1\}$, such that
   $\Gamma = \sum_\alpha t_\alpha|\Phi_\alpha\rangle\langle\Phi_\alpha|$ is an $N$-fermion
   density matrix with one-particle reduced density matrix $\gamma$, where $\Phi_\alpha$ is the
   Slater determinant of the columns $c_\alpha(0), \dots, c_\alpha(n)$ of $U$.

Source: A. J. Coleman, *Structure of Fermion Density Matrices*, Reviews of Modern Physics 35
(1963), 668–686, as cited in M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*,
Communications in Mathematical Physics 282 (2008), 287–322, §3.2.1, the remark after the proof
of Theorem 3, reference [5] (not read; unverified). Part 1, in terms of the spectrum of
$\gamma$: M. Altunbulak and A. Klyachko, *The Pauli Principle Revisited*, Communications in
Mathematical Physics 282 (2008), 287–322, §3.2.1, Theorem 3 and the remark after its proof on a
one-column diagram; numbers from arXiv:0802.0918v1; https://doi.org/10.1007/s00220-008-0552-z. -/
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
