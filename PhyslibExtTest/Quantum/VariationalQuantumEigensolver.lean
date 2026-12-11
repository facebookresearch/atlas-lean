/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Quantum.VariationalQuantumEigensolver

/-!
# Variational quantum eigensolver tests

Corollaries exercise exact energies, a three-batch experiment with two shots per term, sector
attainment, electron-number conservation, two-dimensional sector coordinates, and both
counterexamples of `Quantum.VariationalQuantumEigensolver.variationalQuantumEigensolver`.
-/

namespace PhyslibExtTest.Quantum.VariationalQuantumEigensolver

open Matrix _root_.Quantum.FiniteState _root_.Quantum.VariationalQuantumEigensolver

example (M : Model 1 1 2) (θ : Fin 1 → ℝ) :
    ‖prepared M θ‖ = 1 ∧
    Finset.univ.inf' Finset.univ_nonempty M.hermitian.eigenvalues ≤
      ∑ l, M.weights l * expectationValue (M.pauli l) (prepared M θ) := by
  have h := (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
    (fun _ => 0) (fun _ _ => 0) 3 (by decide)).1 θ
  exact ⟨h.1, h.2.2.1 ▸ h.2.2.2⟩

example (M : Model 1 1 2) (θ₀ : Fin 1 → ℝ)
    (update : List ((Fin 1 → ℝ) × ℝ) → (Fin 1 → ℝ))
    (x : Fin 3 → Samples 1 2 (fun _ => 2)) :
    (experiment M (fun _ => 2) θ₀ update (List.ofFn x)).1.length = 3 ∧
    ∃ r ∈ (experiment M (fun _ => 2) θ₀ update (List.ofFn x)).1,
      ∀ s ∈ (experiment M (fun _ => 2) θ₀ update (List.ofFn x)).1, r.2 ≤ s.2 := by
  obtain ⟨hlen, r, _, hr, hmin⟩ :=
    (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
      θ₀ update 3 (by decide)).2.1 x
  exact ⟨hlen, r, hr, hmin⟩

example (M : Model 1 1 2) (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
    (hS : ∀ ψ ∈ S, WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) ∈ S)
    (hne : ∃ ψ ∈ S, IsNormalized ψ) :
    ∃ ψ ∈ S, IsNormalized ψ ∧
      expectationValue M.hamiltonian ψ = sInf (sectorEnergies M S) := by
  have h := (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
    (fun _ => 0) (fun _ _ => 0) 3 (by decide)).2.2.1 S hS hne
  obtain ⟨ψ, ⟨hm, hn⟩, he⟩ := h.1.1
  exact ⟨ψ, hm, hn, he⟩

example (M : Model 1 1 2) (number : Matrix (Fin 2) (Fin 2) ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
    (hS : S = Module.End.eigenspace (Matrix.toEuclideanLin number) ((1 : ℕ) : ℂ))
    (hH : ∀ ψ ∈ S, WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) ∈ S)
    (href : M.reference ∈ S)
    (hcomm : ∀ θ, Commute (M.circuit θ : Matrix _ _ ℂ) number) (θ : Fin 1 → ℝ) :
    sInf (sectorEnergies M S) ≤ energy M θ := by
  have h := (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
    (fun _ => 0) (fun _ _ => 0) 3 (by decide)).2.2.1 S hH ⟨M.reference, href, M.normalized⟩
  exact h.2.1 (h.2.2.1 number 1 hS href hcomm) θ

example (M : Model 2 2 3) (S : Submodule ℂ (EuclideanSpace ℂ (Fin 4)))
    (hS : ∀ ψ ∈ S, WithLp.toLp 2 (M.hamiltonian *ᵥ ψ.ofLp) ∈ S)
    (hne : ∃ ψ ∈ S, IsNormalized ψ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.IsHermitian)
    (j : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 4))
    (hr : LinearMap.range j.toLinearMap = S)
    (hj : ∀ φ, WithLp.toLp 2 (M.hamiltonian *ᵥ (j φ).ofLp) =
      j (WithLp.toLp 2 (B *ᵥ φ.ofLp))) (φ : EuclideanSpace ℂ (Fin 2)) (hφ : IsNormalized φ) :
    Finset.univ.inf' Finset.univ_nonempty hB.eigenvalues = sInf (sectorEnergies M S) ∧
    sInf (sectorEnergies M S) ≤ expectationValue B φ := by
  have h := (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
    (fun _ => 0) (fun _ _ => 0) 3 (by decide)).2.2.1 S hS hne
  have hb := h.2.2.2 2 B hB j hr hj
  exact ⟨hb.1, hb.2 φ hφ⟩

example (M : Model 1 1 2) :
    ∃ (q m L : ℕ) (M' : Model q m L) (shots : Fin L → ℕ)
        (θ₀ : Fin m → ℝ) (update : List ((Fin m → ℝ) × ℝ) → (Fin m → ℝ))
        (xs : List (Samples q L shots)),
      (∀ l, 0 < shots l) ∧ 0 < (experiment M' shots θ₀ update xs).2 ∧
      ∃ r ∈ (experiment M' shots θ₀ update xs).1,
        r.2 < Finset.univ.inf' Finset.univ_nonempty M'.hermitian.eigenvalues := by
  classical
  obtain ⟨q, m, L, M', shots, hshots, θ₀, update, steps, x, _, hm, r, ha, hl⟩ :=
    (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
      (fun _ => 0) (fun _ _ => 0) 3 (by decide)).2.2.2.1
  exact ⟨q, m, L, M', shots, θ₀, update, List.ofFn x, hshots, hm, r, List.argmin_mem ha, hl⟩

example (M : Model 1 1 2) :
    ∃ (q m L : ℕ) (M' : Model q m L)
        (number : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) (N : ℕ),
      number.IsHermitian ∧ Commute M'.hamiltonian number ∧
      (∃ ψ ∈ Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ), IsNormalized ψ) ∧
      Finset.univ.inf' Finset.univ_nonempty M'.hermitian.eigenvalues <
        sInf (sectorEnergies M'
          (Module.End.eigenspace (Matrix.toEuclideanLin number) (N : ℂ))) := by
  obtain ⟨q, m, L, M', number, N, hn, hc, hS, ψ, _, _, he, hl⟩ :=
    (variationalQuantumEigensolver M (fun _ => 2) (by intro l; decide)
      (fun _ => 0) (fun _ _ => 0) 3 (by decide)).2.2.2.2
  exact ⟨q, m, L, M', number, N, hn, hc, hS, he ▸ hl⟩

end PhyslibExtTest.Quantum.VariationalQuantumEigensolver
