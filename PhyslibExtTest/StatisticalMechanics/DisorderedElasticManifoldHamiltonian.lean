/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.DisorderedElasticManifoldHamiltonian

/-!

# Tests for the disordered elastic manifold Hamiltonian

-/

@[expose] public section

open MeasureTheory WantedExt.StatisticalMechanics

namespace PhyslibExtTest.StatisticalMechanics.DisorderedElasticManifoldHamiltonian

/-!

## A. Free energy and Gibbs density

-/

/-- The free energy is `-(1/β) log Z`, and the Gibbs density is `Z⁻¹ exp (-β H)`. -/
example (d N : ℕ) (hd : 0 < d) (hN : 0 < N)
    (a b : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) (hΛ : Λ.Nonempty)
    (hbox : ∀ x : Fin d → ℤ, x ∈ Λ ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i)
    (boundary : Finset (Fin d → ℤ))
    (hboundary : ∀ y : Fin d → ℤ, y ∈ boundary ↔
      y ∉ Λ ∧ ∃ x ∈ Λ, (∑ i, |x i - y i|) = 1)
    (edges : Finset (Sym2 (Fin d → ℤ)))
    (hedges : ∀ x y : Fin d → ℤ, s(x, y) ∈ edges ↔
      (x ∈ Λ ∨ y ∈ Λ) ∧ x ∈ Λ ∪ boundary ∧ y ∈ Λ ∪ boundary ∧
        (∑ i, |x i - y i|) = 1)
    (κ β : ℝ) (hκ : 0 < κ) (hβ : 0 < β)
    (η : boundary → EuclideanSpace ℝ (Fin N))
    (V : Λ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hV : Measurable (fun p : Λ × EuclideanSpace ℝ (Fin N) => V p.1 p.2))
    (hlocal : ∀ (x : Λ) (z : EuclideanSpace ℝ (Fin N)),
      ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ t : EuclideanSpace ℝ (Fin N),
        ‖t - z‖ < r → |V x t| ≤ C)
    (hsubquadratic : ∀ (x : Λ) (ε : ℝ), 0 < ε →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ z : EuclideanSpace ℝ (Fin N),
        R ≤ ‖z‖ → |V x z| ≤ ε * ‖z‖ ^ 2) :
    let H := (finite_volume_disordered_elastic_manifold_hamiltonian d N hd hN a b Λ hΛ hbox
      boundary hboundary edges hedges κ β hκ hβ η V hV hlocal hsubquadratic).1
    H.freeEnergy = -(1 / β) * Real.log H.partitionFunction ∧
      ∀ u, H.gibbsDensity u = H.partitionFunction⁻¹ * Real.exp (-β * H.hamiltonian u) := by
  intro H
  have h := (finite_volume_disordered_elastic_manifold_hamiltonian d N hd hN a b Λ hΛ hbox
    boundary hboundary edges hedges κ β hκ hβ η V hV hlocal hsubquadratic).2
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

end PhyslibExtTest.StatisticalMechanics.DisorderedElasticManifoldHamiltonian
