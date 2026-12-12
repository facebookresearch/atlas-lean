/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Lieb's theorem on the ground-state spin of the half-filled Hubbard model

For the repulsive Hubbard model at half filling on a connected bipartite graph with an even
number of sites, the ground state is unique up to the `(2S + 1)`-fold spin degeneracy and has
total spin `S = ½ ||V₊| - |V₋||`.

## Conventions

* The fermionic Fock space over `ℓ²(V) ⊗ ℂ²` is any complex Hilbert space `𝓕` of dimension
  `2^{2|V|}` with annihilation operators `c x σ` obeying the canonical anticommutation relations;
  every such representation is irreducible and unitarily equivalent to the standard Fock
  representation, so all statements are independent of the choice.
* Spin index `0` is `↑` and `1` is `↓`; `c†` is the Hilbert adjoint.
* `S = ½ ||V₊| - |V₋||`, so `2S + 1 = ||V₊| - |V₋|| + 1` and `S(S + 1)` is computed in `ℂ`.

## Sources

* Elliott H. Lieb, *Two theorems on the Hubbard model*, Physical Review Letters 62 (1989)
  1201–1204, https://doi.org/10.1103/physrevlett.62.1201.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {𝓕 : Type*} [NormedAddCommGroup 𝓕] [InnerProductSpace ℂ 𝓕] [CompleteSpace 𝓕]

/-- The operators `c x σ` satisfy the canonical anticommutation relations
`{c_{xσ}, c†_{yτ}} = δ_{xy} δ_{στ}` and `{c_{xσ}, c_{yτ}} = 0`. -/
def IsCAR (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) : Prop :=
  (∀ x σ y τ, c x σ * ContinuousLinearMap.adjoint (c y τ) +
      ContinuousLinearMap.adjoint (c y τ) * c x σ = if x = y ∧ σ = τ then 1 else 0) ∧
    ∀ x σ y τ, c x σ * c y τ + c y τ * c x σ = 0

/-- The occupation number `n_{xσ} = c†_{xσ} c_{xσ}`. -/
def occupation (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) (x : V) (σ : Fin 2) : 𝓕 →L[ℂ] 𝓕 :=
  ContinuousLinearMap.adjoint (c x σ) * c x σ

/-- The particle number `N̂ = ∑_{x, σ} n_{xσ}`. -/
def particleNumber (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) : 𝓕 →L[ℂ] 𝓕 :=
  ∑ x, ∑ σ, occupation c x σ

/-- The Hubbard Hamiltonian
`H = ∑_σ ∑_{x, y} t_{xy} c†_{xσ} c_{yσ} + U ∑_x n_{x↑} n_{x↓}`. -/
def hubbardHamiltonian (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) (t : Matrix V V ℝ) (U : ℝ) :
    𝓕 →L[ℂ] 𝓕 :=
  (∑ σ, ∑ x, ∑ y, (t x y : ℂ) • (ContinuousLinearMap.adjoint (c x σ) * c y σ)) +
    (U : ℂ) • ∑ x, occupation c x 0 * occupation c x 1

/-- The total spin components `S_a = ½ ∑_x ∑_{σ, τ} c†_{xσ} (σ_a)_{στ} c_{xτ}`, written out with
the Pauli matrices: `S_x = ½ ∑ (c†↑ c↓ + c†↓ c↑)`, `S_y = ½ ∑ (-i c†↑ c↓ + i c†↓ c↑)`,
`S_z = ½ ∑ (n↑ - n↓)`; the result is `S⃗² = S_x² + S_y² + S_z²`. -/
def totalSpinSq (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) : 𝓕 →L[ℂ] 𝓕 :=
  let Sx : 𝓕 →L[ℂ] 𝓕 := (1 / 2 : ℂ) • ∑ x,
    (ContinuousLinearMap.adjoint (c x 0) * c x 1 + ContinuousLinearMap.adjoint (c x 1) * c x 0)
  let Sy : 𝓕 →L[ℂ] 𝓕 := (1 / 2 : ℂ) • ∑ x,
    ((-Complex.I) • (ContinuousLinearMap.adjoint (c x 0) * c x 1) +
      Complex.I • (ContinuousLinearMap.adjoint (c x 1) * c x 0))
  let Sz : 𝓕 →L[ℂ] 𝓕 := (1 / 2 : ℂ) • ∑ x, (occupation c x 0 - occupation c x 1)
  Sx * Sx + Sy * Sy + Sz * Sz

/-- **Lieb's theorem.** Let `G` be a finite connected graph with `|V|` even and bipartition
`V = V₊ ⊔ V₋` (`V₊ = Vp`) such that every edge joins `V₊` to `V₋`; let `t` be real symmetric with
`t_{xy} ≠ 0` exactly on the edges (so `t_{xx} = 0`), and `U > 0`. Restrict the Hubbard
Hamiltonian to the half-filled subspace `N̂ = |V|`. Then its lowest eigenvalue `E₀` has an
eigenspace of dimension `2S + 1`, consisting of eigenvectors of `S⃗²` with eigenvalue `S(S + 1)`,
where `S = ½ ||V₊| - |V₋||`. The signs of the `t_{xy}` do not matter.

Sources: Elliott H. Lieb, *Two theorems on the Hubbard model*, Physical Review Letters 62
(1989) 1201–1204, https://doi.org/10.1103/physrevlett.62.1201. -/
public theorem_wanted lieb_hubbard_ground_state_spin [FiniteDimensional ℂ 𝓕]
    (G : SimpleGraph V) (hG : G.Connected) (hV : Even (Fintype.card V)) (Vp : Finset V)
    (hbip : ∀ x y, G.Adj x y → (x ∈ Vp ↔ y ∉ Vp))
    (t : Matrix V V ℝ) (ht : t.IsSymm) (htG : ∀ x y, t x y ≠ 0 ↔ G.Adj x y)
    (U : ℝ) (hU : 0 < U)
    (c : V → Fin 2 → 𝓕 →L[ℂ] 𝓕) (hc : IsCAR c)
    (hdim : Module.finrank ℂ 𝓕 = 2 ^ (2 * Fintype.card V)) :
    let H := hubbardHamiltonian c t U
    let halfFilled : Submodule ℂ 𝓕 :=
      LinearMap.ker (particleNumber c - (Fintype.card V : ℂ) • (1 : 𝓕 →L[ℂ] 𝓕)).toLinearMap
    let twoS : ℕ := ((Vp.card : ℤ) - ((Finset.univ \ Vp).card : ℤ)).natAbs
    let S : ℂ := (twoS : ℂ) / 2
    ∃ E₀ : ℝ,
      (∀ (E : ℝ) (ψ : 𝓕), ψ ∈ halfFilled → ψ ≠ 0 → H ψ = (E : ℂ) • ψ → E₀ ≤ E) ∧
      let ground : Submodule ℂ 𝓕 :=
        halfFilled ⊓ LinearMap.ker (H - (E₀ : ℂ) • (1 : 𝓕 →L[ℂ] 𝓕)).toLinearMap
      Module.finrank ℂ ground = twoS + 1 ∧
        ∀ ψ ∈ ground, totalSpinSq c ψ = (S * (S + 1)) • ψ

end WantedExt.Chemistry.MolecularDynamics
