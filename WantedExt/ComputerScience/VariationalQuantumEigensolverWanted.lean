/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Quantum.FiniteState
public import MathlibExt.Quantum.PauliExpansion
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace Quantum.VariationalQuantumEigensolver

open Matrix Quantum.FiniteState

/-- A Pauli Hamiltonian, a normalized reference and a circuit denotation on `q` qubits.
The coordinate equivalence identifies bitstrings with `Fin (2 ^ q)`. The measurement bases
are orthonormal eigenbases of the Pauli terms, with their actual eigenvalues. -/
structure Model (q m L : ℕ) where
  coordinates : (Fin q → ZMod 2) ≃ Fin (2 ^ q)
  pauli : Fin L → Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  pauliStrings : ∀ l, ∃ a b : Fin q → ZMod 2,
    pauli l = Matrix.reindex coordinates coordinates
      (MathlibExt.Quantum.PauliExpansion.hermPauli a b)
  weights : Fin L → ℝ
  hamiltonian : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ
  expansion : hamiltonian = ∑ l, (weights l : ℂ) • pauli l
  hermitian : hamiltonian.IsHermitian
  reference : EuclideanSpace ℂ (Fin (2 ^ q))
  normalized : IsNormalized reference
  circuit : (Fin m → ℝ) → Matrix.unitaryGroup (Fin (2 ^ q)) ℂ
  basis : Fin L → OrthonormalBasis (Fin (2 ^ q)) ℂ (EuclideanSpace ℂ (Fin (2 ^ q)))
  outcomes : Fin L → Fin (2 ^ q) → ℝ
  eigenbasis : ∀ l i, WithLp.toLp 2 (pauli l *ᵥ (basis l i).ofLp) =
    (outcomes l i : ℂ) • basis l i

/-- The state prepared by the circuit. -/
def prepared {q m L : ℕ} (M : Model q m L) (θ : Fin m → ℝ) :
    EuclideanSpace ℂ (Fin (2 ^ q)) :=
  WithLp.toLp 2 ((M.circuit θ : Matrix _ _ ℂ) *ᵥ M.reference.ofLp)

/-- Exact energy, defined by the observable expectation postulate. -/
noncomputable def energy {q m L : ℕ} (M : Model q m L) (θ : Fin m → ℝ) : ℝ :=
  expectationValue M.hamiltonian (prepared M θ)

/-- Individual eigenbasis outcomes, with a separate number of copies for each Pauli term. -/
abbrev Samples (q L : ℕ) (shots : Fin L → ℕ) :=
  (l : Fin L) → Fin (shots l) → Fin (2 ^ q)

/-- The sample mean of the measured eigenvalues of one Pauli term. -/
noncomputable def pauliEstimate {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (x : Samples q L shots) (l : Fin L) : ℝ :=
  (∑ j, M.outcomes l (x l j)) / shots l

/-- Hamiltonian averaging combines the Pauli sample means using the Hamiltonian's coefficients. -/
noncomputable def sampledEnergy {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (x : Samples q L shots) : ℝ :=
  ∑ l, M.weights l * pauliEstimate M shots x l

/-- Joint probability of one measurement batch on independent prepared copies.
Independence is conditional on the current circuit parameters. -/
noncomputable def batchMass {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (θ : Fin m → ℝ) (x : Samples q L shots) : ℝ :=
  ∏ l, ∏ j, bornProb (M.basis l) (prepared M θ) (x l j)

/-- A finite VQE experiment. The accumulator stores the observed parameter/energy history and
its path probability. The classical optimizer reads the entire preceding history; a fresh
independent batch is measured after each update. -/
noncomputable def experiment {q m L : ℕ} (M : Model q m L) (shots : Fin L → ℕ)
    (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ))
    (xs : List (Samples q L shots)) : List ((Fin m → ℝ) × ℝ) × ℝ :=
  xs.foldl (fun acc x =>
    let θ := if acc.1.isEmpty then θ₀ else update acc.1
    (acc.1 ++ [(θ, sampledEnergy M shots x)], acc.2 * batchMass M shots θ x)) ([], 1)

/-- Return the observed estimate of least energy together with its parameters, retaining the
first observation in a tie. An empty history has no result. -/
noncomputable def best {m : ℕ} (history : List ((Fin m → ℝ) × ℝ)) :
    Option ((Fin m → ℝ) × ℝ) :=
  match history with
  | [] => none
  | r :: rs => some (rs.foldl (fun a b => if b.2 < a.2 then b else a) r)

/-- Exact energies of normalized states in a sector. In particular, an electron-number sector
is `Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ)`. -/
noncomputable def sectorEnergies {q m L : ℕ} (M : Model q m L)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ q)))) : Set ℝ :=
  expectationValue M.hamiltonian '' {ψ | ψ ∈ S ∧ IsNormalized ψ}

/-- **Variational quantum eigensolver.** For a real-weighted Pauli Hamiltonian, VQE prepares
parametrized circuit states, measures each term in an eigenbasis on independent copies,
combines the sample means and updates the parameters with a classical optimizer. After any
positive finite number of batches it returns the best sampled estimate and its parameters.
The exact energy equals the conjugated expectation and the weighted sum of Pauli expectations,
and is bounded below by the full Hamiltonian's smallest eigenvalue. Hamiltonian averaging is
unbiased at fixed parameters; selecting the best observation does not give an upper bound,
as witnessed by a positive-probability experiment below the smallest eigenvalue.

For any nonempty invariant sector, its minimum energy is attained by an eigenstate and bounds
all prepared states that lie in the sector. An electron-number reference and an ansatz commuting
with the number observable suffice. Expressing the restricted Hamiltonian in orthonormal sector
coordinates gives that same minimum. Without sector confinement the full-matrix bound applies,
and its minimum can occur outside the chosen sector.

Positive shot counts and a positive stopping count express actual finite sampling and a
nonempty set of observations, not optimizer convergence. `circuit` is the unitary denotation of
the parametrized circuit; no specific gate set or optimization routine is prescribed.
Hermiticity is a certificate for the real-weighted Pauli expansion. The full-matrix bound uses
`Quantum.FiniteState.inf'_eigenvalues_le_expectationValue`.

Sources: A. Peruzzo et al., *A variational eigenvalue solver on a photonic quantum processor*,
Nature Communications 5 (2014), 4213, main text and Fig. 1,
https://doi.org/10.1038/ncomms5213; Y. Cao et al., *Quantum Chemistry in the Age of Quantum
Computing*, Chemical Reviews 119 (2019), 10856–10915, Section 5.1, steps 1–4
(arXiv:1812.09976v2), https://doi.org/10.1021/acs.chemrev.8b00803. -/
theorem_wanted variationalQuantumEigensolver {q m L : ℕ} (M : Model q m L)
    (shots : Fin L → ℕ) (hshots : ∀ l, 0 < shots l) (θ₀ : Fin m → ℝ)
    (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ)) (steps : ℕ) (hsteps : 0 < steps) :
    (∀ θ,
      IsNormalized (prepared M θ) ∧
      inner ℂ M.reference
          (WithLp.toLp 2 (((M.circuit θ : Matrix _ _ ℂ)ᴴ * M.hamiltonian *
            (M.circuit θ : Matrix _ _ ℂ)) *ᵥ M.reference.ofLp)) = (energy M θ : ℂ) ∧
      energy M θ = ∑ l, M.weights l * expectationValue (M.pauli l) (prepared M θ) ∧
      Finset.univ.inf' Finset.univ_nonempty M.hermitian.eigenvalues ≤ energy M θ) ∧
    (∀ θ,
      (∀ x : Samples q L shots, 0 ≤ batchMass M shots θ x) ∧
      (∑ x : Samples q L shots, batchMass M shots θ x) = 1 ∧
      (∀ l, (∑ x : Samples q L shots,
        batchMass M shots θ x * pauliEstimate M shots x l) =
          expectationValue (M.pauli l) (prepared M θ)) ∧
      (∑ x : Samples q L shots, batchMass M shots θ x * sampledEnergy M shots x) =
        energy M θ) ∧
    ((∑ x : Fin steps → Samples q L shots,
      (experiment M shots θ₀ update (List.ofFn x)).2) = 1 ∧
      ∀ x : Fin steps → Samples q L shots,
        let trial := experiment M shots θ₀ update (List.ofFn x)
        0 ≤ trial.2 ∧ trial.1.length = steps ∧
        ∃ r, best trial.1 = some r ∧ r ∈ trial.1 ∧ ∀ s ∈ trial.1, r.2 ≤ s.2) ∧
    (∀ S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ q))),
      (∀ ψ ∈ S, WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) ∈ S) →
      (∃ ψ ∈ S, IsNormalized ψ) →
      (∃ ψ ∈ S, IsNormalized ψ ∧
        WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) = ((sInf (sectorEnergies M S) : ℝ) : ℂ) • ψ) ∧
      IsLeast (sectorEnergies M S) (sInf (sectorEnergies M S)) ∧
      ((∀ θ, prepared M θ ∈ S) → ∀ θ, sInf (sectorEnergies M S) ≤ energy M θ) ∧
      (∀ (number : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) (N : ℕ),
        S = Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ) →
        M.reference ∈ S →
        (∀ θ, Commute (M.circuit θ : Matrix _ _ ℂ) number) →
        ∀ θ, prepared M θ ∈ S) ∧
      (∀ (k : ℕ) [NeZero k] (B : Matrix (Fin k) (Fin k) ℂ) (hB : B.IsHermitian)
          (j : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ q))),
        LinearMap.range j.toLinearMap = S →
        (∀ φ, WithLp.toLp 2 (M.hamiltonian *ᵥ (j φ).ofLp) =
          j (WithLp.toLp 2 (B *ᵥ φ.ofLp))) →
        Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues = sInf (sectorEnergies M S) ∧
        ∀ φ, IsNormalized φ → sInf (sectorEnergies M S) ≤ expectationValue B φ)) ∧
    (∃ (q' m' L' : ℕ) (M' : Model q' m' L') (shots' : Fin L' → ℕ),
      (∀ l, 0 < shots' l) ∧
      ∃ (θ₀' : Fin m' → ℝ) (update' : List ((Fin m' → ℝ) × ℝ) → (Fin m' → ℝ))
          (steps' : ℕ) (x : Fin steps' → Samples q' L' shots'),
        0 < steps' ∧ 0 < (experiment M' shots' θ₀' update' (List.ofFn x)).2 ∧
        ∃ r, best (experiment M' shots' θ₀' update' (List.ofFn x)).1 = some r ∧
          r.2 < Finset.univ.inf' Finset.univ_nonempty M'.hermitian.eigenvalues) ∧
    (∃ (q' m' L' : ℕ) (M' : Model q' m' L')
        (number : Matrix (Fin (2 ^ q')) (Fin (2 ^ q')) ℂ) (N : ℕ),
      number.IsHermitian ∧ Commute M'.hamiltonian number ∧
      let S := Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ)
      (∃ ψ ∈ S, IsNormalized ψ) ∧
      ∃ ψ, ψ ∉ S ∧ IsNormalized ψ ∧
        expectationValue M'.hamiltonian ψ =
          Finset.univ.inf' Finset.univ_nonempty M'.hermitian.eigenvalues ∧
        expectationValue M'.hamiltonian ψ < sInf (sectorEnergies M' S))

end Quantum.VariationalQuantumEigensolver
