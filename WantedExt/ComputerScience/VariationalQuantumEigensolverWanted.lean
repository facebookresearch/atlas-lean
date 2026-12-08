/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Quantum.VariationalQuantumEigensolverDefs
public import Mathlib.Data.List.MinMax

@[expose] public section

namespace Quantum.VariationalQuantumEigensolver

open Matrix Quantum.FiniteState

/-- **Finite-sample and sector guarantees for VQE.** For a real-weighted Pauli Hamiltonian, VQE
prepares parametrized circuit states, measures each term in an eigenbasis on independent copies,
combines the sample means and updates the parameters with a classical optimizer. After any
positive finite number of batches it returns the best sampled estimate and its parameters. The
exact energy equals the conjugated expectation and the weighted sum of Pauli expectations, and
is bounded below by the full Hamiltonian's smallest eigenvalue. Selecting the best observation
does not give an upper bound, as witnessed by a positive-probability experiment below the
smallest eigenvalue.

For any invariant sector containing a unit vector, its minimum energy bounds the energy of every
prepared state when all prepared states lie in the sector. An electron-number reference and an
ansatz commuting with the number observable suffice. Expressing the restricted Hamiltonian in
orthonormal sector coordinates gives that same minimum. Without sector confinement the full-matrix
bound applies, and its minimum can occur outside the chosen sector.

Positive shot counts and a positive stopping count express actual finite sampling and a nonempty set
of observations, not optimizer convergence. `circuit` is the unitary denotation of the parametrized
circuit; no specific gate set or optimization routine is prescribed. Hermiticity is a certificate
for the real-weighted Pauli expansion. Returning the first minimum of the history on ties is a
convention of this model.

Sources: A. Peruzzo et al., *A variational eigenvalue solver on a photonic quantum processor*,
Nature Communications 5 (2014), 4213, main text and Fig. 1, https://doi.org/10.1038/ncomms5213;
Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chemical Reviews 119 (2019),
10856–10915, Section 5.1, steps 1–4 (arXiv:1812.09976v2),
https://doi.org/10.1021/acs.chemrev.8b00803. -/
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
    (∀ x : Fin steps → Samples q L shots,
        let trial := experiment M shots θ₀ update (List.ofFn x)
        trial.1.length = steps ∧
        ∃ r, List.argmin Prod.snd trial.1 = some r ∧ r ∈ trial.1 ∧ ∀ s ∈ trial.1, r.2 ≤ s.2) ∧
    (∀ S : Submodule ℂ (EuclideanSpace ℂ (Fin (2 ^ q))),
      (∀ ψ ∈ S, WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) ∈ S) →
      (∃ ψ ∈ S, IsNormalized ψ) →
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
        ∃ r, List.argmin Prod.snd (experiment M' shots' θ₀' update' (List.ofFn x)).1 = some r ∧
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
