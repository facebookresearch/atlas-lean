/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic

/-! # The spin-exchange operator identity -/

open Matrix Kronecker Complex

namespace WantedExt.Physics

/-- Let `σ 0 = !![0, 1; 1, 0]`, `σ 1 = !![0, -I; I, 0]` and `σ 2 = !![1, 0; 0, -1]` be the Pauli
matrices
of `ℂ²` (the matrices `pauliMatrix (Sum.inr a)` of Physlib), and
on `ℂ² ⊗ ℂ² = ℂ ^ (Fin 2 × Fin 2)` let `σ₁ · σ₂ = ∑ a, σ a ⊗ₖ σ a`. Let `P₁₂` be the matrix that
swaps the factors, `P₁₂ (u ⊗ v) = v ⊗ u` for the tensor `u ⊗ v = fun p => u p.1 * v p.2`. Write
`↑`, `↓`
for `![1, 0]` and `![0, 1]`, `Sym` for the span of `↑ ⊗ ↑`, `↓ ⊗ ↓` and `↑ ⊗ ↓ + ↓ ⊗ ↑`, and `Anti`
for the span of `↑ ⊗ ↓ - ↓ ⊗ ↑`. Then:

1. `P₁₂ = (1 / 2) * (1 + σ₁ · σ₂)`, equivalently `σ₁ · σ₂ = 2 * P₁₂ - 1`;
2. `Sym` has dimension `3`, `σ₁ · σ₂` has eigenvalue `1` on it and eigenvalue `-3` on `Anti`;
3. with `S_j = (ħ / 2) • σ_j` and `S = S₁ + S₂`, `S₁ · S₂ = (ħ ^ 2 / 4) * (2 * P₁₂ - 1)` and
   `S · S = ħ ^ 2 * (1 + P₁₂)`, which acts as `2 * ħ ^ 2` on `Sym` and as `0` on `Anti`;
4. for `J : ℝ`, the operator `-J * S₁ · S₂` acts as `-J * ħ ^ 2 / 4` on `Sym` and as
   `3 * J * ħ ^ 2 / 4` on `Anti`;
5. on `(ℂ²) ^ ⊗ N`, written as functions of `Fin N → Fin 2`, for sites `i ≠ j`,
   `σ_i · σ_j = 2 * P_ij - 1`, where `σ_i` acts as `σ a` on site `i` and as the identity elsewhere
   and `P_ij` swaps the factors `i` and `j`; hence for symmetric real couplings `J` the Heisenberg
   Hamiltonian `H = -∑_{i < j} J i j * σ_i · σ_j` equals `∑_{i < j} (-2 * J i j) * P_ij +
   (∑_{i < j} J i j) * 1`, and commutes with the permutation operator of every `π` that preserves
   the couplings, `J (π i) (π j) = J i j`.

That the coupling in a given magnetic material has a particular sign is an empirical matter.

Source: "Pauli matrices", Wikipedia, section "Relation with the permutation operator" (revision
1385026714); P. A. M. Dirac, *Quantum mechanics of many-electron systems*, Proceedings of the Royal
Society of London A 123 (1929), 714–733; W. Heisenberg, *Zur Theorie des Ferromagnetismus*,
Zeitschrift für Physik 49 (1928), 619–636. -/
public theorem_wanted spin_exchange_identity (ħ : ℝ) (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hP : ∀ u v : Fin 2 → ℂ, P *ᵥ (fun p => u p.1 * v p.2) = fun p => v p.1 * u p.2) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]
    let σσ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ a : Fin 3, σ a ⊗ₖ σ a
    let tp : (Fin 2 → ℂ) → (Fin 2 → ℂ) → Fin 2 × Fin 2 → ℂ := fun u v p => u p.1 * v p.2
    let up : Fin 2 → ℂ := ![1, 0]
    let dn : Fin 2 → ℂ := ![0, 1]
    let Sym : Submodule ℂ (Fin 2 × Fin 2 → ℂ) :=
      Submodule.span ℂ {tp up up, tp dn dn, tp up dn + tp dn up}
    let Anti : Submodule ℂ (Fin 2 × Fin 2 → ℂ) := Submodule.span ℂ {tp up dn - tp dn up}
    let S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a => ((ħ : ℂ) / 2) • σ a
    let S₁S₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ∑ a : Fin 3, S a ⊗ₖ S a
    let SS : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      ∑ a : Fin 3,
        (S a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ S a) ^ 2
    (P = (1 / 2 : ℂ) • (1 + σσ) ∧ σσ = 2 • P - 1) ∧
    (Module.finrank ℂ Sym = 3 ∧ (∀ x ∈ Sym, σσ *ᵥ x = x) ∧ (∀ x ∈ Anti, σσ *ᵥ x = (-3 : ℂ) • x)) ∧
    (S₁S₂ = ((ħ : ℂ) ^ 2 / 4) • (2 • P - 1) ∧ SS = (ħ : ℂ) ^ 2 • (1 + P) ∧
      (∀ x ∈ Sym, SS *ᵥ x = (2 * (ħ : ℂ) ^ 2) • x) ∧ (∀ x ∈ Anti, SS *ᵥ x = 0)) ∧
    (∀ J : ℝ, (∀ x ∈ Sym, (-(J : ℂ) • S₁S₂) *ᵥ x = (-(J : ℂ) * (ħ : ℂ) ^ 2 / 4) • x) ∧
      (∀ x ∈ Anti, (-(J : ℂ) • S₁S₂) *ᵥ x = (3 * (J : ℂ) * (ħ : ℂ) ^ 2 / 4) • x)) ∧
    ∀ (N : ℕ) (J : Fin N → Fin N → ℝ), (∀ i j, J i j = J j i) →
      let site : Matrix (Fin 2) (Fin 2) ℂ → Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
        fun A i => Matrix.of fun s t =>
          A (s i) (t i) * ∏ k ∈ Finset.univ.erase i, (if s k = t k then 1 else 0)
      let perm : Equiv.Perm (Fin N) → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun π =>
        (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ).submatrix (fun s => s ∘ π) id
      let dotN : Fin N → Fin N → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ := fun i j =>
        ∑ a : Fin 3, site (σ a) i * site (σ a) j
      let H : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
        -∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (J i j : ℂ) • dotN i j
      (∀ i j : Fin N, i ≠ j → dotN i j = 2 • perm (Equiv.swap i j) - 1) ∧
      H = ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          (-2 * (J i j : ℂ)) • perm (Equiv.swap i j) +
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (J i j : ℂ)) • 1 ∧
      ∀ π : Equiv.Perm (Fin N), (∀ i j, J (π i) (π j) = J i j) → Commute H (perm π)

end WantedExt.Physics
