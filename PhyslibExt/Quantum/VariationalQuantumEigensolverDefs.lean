/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Quantum.FiniteState
public import CSLibExt.QuantumInformation.PauliExpansion
public import Mathlib.Data.List.OfFn

/-!

# The variational quantum eigensolver model

## i. Overview

The finite model of the variational quantum eigensolver (VQE): a real-weighted Pauli Hamiltonian
with a reference state and a parametrized circuit, exact energies, sampled Pauli estimates on
independent copies, the probability of a measurement batch, the finite experiment that feeds the
history to a classical optimizer, and the exact energies of a sector. The statement about it is
`Quantum.VariationalQuantumEigensolver.variationalQuantumEigensolver` in
`WantedExt.ComputerScience.VariationalQuantumEigensolverWanted`.

## ii. Key results

- `Model`, `prepared`, `energy`, `Samples`, `pauliEstimate`, `sampledEnergy`, `batchMass`,
  `experiment` and `sectorEnergies`.

## iii. References

- A. Peruzzo et al., *A variational eigenvalue solver on a photonic quantum processor*, Nature
  Communications 5 (2014), 4213, https://doi.org/10.1038/ncomms5213.
- Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chemical Reviews 119 (2019),
  10856–10915, Section 5.1, https://doi.org/10.1021/acs.chemrev.8b00803.

-/

@[expose] public section

namespace Quantum.VariationalQuantumEigensolver

open Matrix Quantum.FiniteState

/-- **Finite model of the variational quantum eigensolver.** On `q` qubits the model specifies
bitstring coordinates, `L` reindexed Hermitian Pauli strings `Pₗ` with real weights `wₗ`, and a
Hermitian matrix `H` equal to `∑ₗ wₗPₗ`. It supplies a unit reference vector `ψ₀`, a family of
unitaries `U(θ)` for `θ ∈ ℝᵐ`, and an orthonormal eigenbasis of each `Pₗ` with its real
eigenvalue labels. -/
structure Model (q m L : ℕ) where
  /-- The identification of `q`-bit strings with `Fin (2 ^ q)`. -/
  coordinates : (Fin q → ZMod 2) ≃ Fin (2 ^ q)
  /-- The Pauli terms `Pₗ`, as matrices in these coordinates. -/
  pauli : Fin L → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  /-- Each term is a reindexed Hermitian Pauli string. -/
  pauliStrings : ∀ l, ∃ a b : Fin q → ZMod 2,
    pauli l = Matrix.reindex coordinates coordinates
      (MathlibExt.Quantum.PauliExpansion.hermPauli a b)
  /-- The real weights `wₗ`. -/
  weights : Fin L → ℝ
  /-- The Hamiltonian `H`. -/
  hamiltonian : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  /-- `H = ∑ₗ wₗPₗ`. -/
  expansion : hamiltonian = ∑ l, (weights l : ℂ) • pauli l
  /-- `H` is Hermitian. -/
  hermitian : hamiltonian.IsHermitian
  /-- The reference vector `ψ₀`. -/
  reference : EuclideanSpace ℂ (Fin (2 ^ q))
  /-- `ψ₀` is a unit vector. -/
  normalized : IsNormalized reference
  /-- The unitaries `U(θ)`. -/
  circuit : (Fin m → ℝ) → Matrix.unitaryGroup (Fin (2 ^ q)) ℂ
  /-- An orthonormal eigenbasis of each `Pₗ`. -/
  basis : Fin L → OrthonormalBasis (Fin (2 ^ q)) ℂ (EuclideanSpace ℂ (Fin (2 ^ q)))
  /-- The real eigenvalue label of each basis vector. -/
  outcomes : Fin L → Fin (2 ^ q) → ℝ
  /-- Each basis vector is an eigenvector of its term with its label as eigenvalue. -/
  eigenbasis : ∀ l i, WithLp.toLp 2 (pauli l *ᵥ (basis l i).ofLp) =
    (outcomes l i : ℂ) • basis l i

/-- **Prepared state of the variational quantum eigensolver.** At parameters `θ` the prepared state
is `U(θ)ψ₀`, where `ψ₀` is the model's reference vector. -/
def prepared {q m L : ℕ} (M : Model q m L) (θ : Fin m → ℝ) :
    EuclideanSpace ℂ (Fin (2 ^ q)) :=
  WithLp.toLp 2 ((M.circuit θ : Matrix _ _ ℂ) *ᵥ M.reference.ofLp)

/-- **Exact energy at circuit parameters.** At `θ` the exact energy is `Re⟨ψ, Hψ⟩`, where `ψ =
U(θ)ψ₀`. -/
noncomputable def energy {q m L : ℕ} (M : Model q m L) (θ : Fin m → ℝ) : ℝ :=
  expectationValue M.hamiltonian (prepared M θ)

/-- **Measurement batch of the variational quantum eigensolver.** A sample batch assigns an
eigenbasis index in `Fin (2 ^ q)` to each term `ℓ` and each shot `j : Fin (shots ℓ)`. These are
indices, not the real eigenvalues. -/
abbrev Samples (q L : ℕ) (shots : Fin L → ℕ) :=
  (l : Fin L) → Fin (shots l) → Fin (2 ^ q)

/-- **Sample mean of one Pauli term.** For a term `ℓ` with positive shot count, the estimate is the
sum of its measured eigenvalues divided by `shots ℓ`; for zero shots it is zero by Lean's
division convention. -/
noncomputable def pauliEstimate {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (x : Samples q L shots) (l : Fin L) : ℝ :=
  (∑ j, M.outcomes l (x l j)) / shots l

/-- **Sampled energy by Hamiltonian averaging.** Hamiltonian averaging combines the Pauli sample
means using the Hamiltonian's coefficients. -/
noncomputable def sampledEnergy {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (x : Samples q L shots) : ℝ :=
  ∑ l, M.weights l * pauliEstimate M shots x l

/-- **Probability of a measurement batch.** At fixed `θ`, the probability of batch `x` is the
product over terms `ℓ` and shots `j` of the Born probabilities of outcome `x(ℓ, j)` in the
`ℓ`-th basis on `U(θ)ψ₀`. -/
noncomputable def batchMass {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (θ : Fin m → ℝ) (x : Samples q L shots) : ℝ :=
  ∏ l, ∏ j, bornProb (M.basis l) (prepared M θ) (x l j)

/-- **Finite experiment of the variational quantum eigensolver.** Start with empty history and mass
one. For each supplied batch `x`, use `θ₀` if the history is empty and otherwise apply `update`
to the history. Append the parameter and sampled energy, and multiply the mass by `batchMass` at
that parameter. Return the history and the mass of this particular sequence of batches. -/
noncomputable def experiment {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ))
    (xs : List (Samples q L shots)) : List ((Fin m → ℝ) × ℝ) × ℝ :=
  xs.foldl (fun acc x =>
    let θ := if acc.1.isEmpty then θ₀ else update acc.1
    (acc.1 ++ [(θ, sampledEnergy M shots x)], acc.2 * batchMass M shots θ x)) ([], 1)

/-- **Exact energies of normalized states in a sector.** In particular, an electron-number sector is
`Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ)`. -/
noncomputable def sectorEnergies {q m L : ℕ} (M : Model q m L)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ q)))) : Set ℝ :=
  expectationValue M.hamiltonian '' {ψ | ψ ∈ S ∧ IsNormalized ψ}

end Quantum.VariationalQuantumEigensolver
