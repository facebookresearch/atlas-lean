/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

/-!
# Well-posedness of the Cahn–Hilliard–nutrient tumour model with Dirichlet data

The page's two theorems for the system of
`Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet`: a weak solution exists and
obeys an energy bound whose constant does not depend on the nutrient relaxation `κ`, and two
weak solutions of the stated regularity depend continuously on their data, so the solution is
unique in that class.

## References

* H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
  conditions modeling tumor growth with chemotaxis", arXiv:1604.00287,
  <https://doi.org/10.48550/arXiv.1604.00287>, Theorem 2.2 (existence and the energy
  inequality) and Theorem 2.4 with Assumption 2 (continuous dependence).
-/

open MeasureTheory Set

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)

open Domains.Biology.CancerGenomics.CahnHilliardNutrientDirichlet

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CahnHilliardNutrientDirichletWanted

/-- **Existence with a `κ`-uniform energy bound.** Under the source's assumptions, for every
admissible datum the system has a weak solution in the stated classes, and the supremum in
time of the potential, the `H¹` norm of the phase field and the weighted `L²` norm of the
nutrient, plus the `L²(0,T;H¹)` norms of the chemical potential and the nutrient, are bounded
by a constant — independent of the nutrient relaxation `κ` — times the data.

Source: H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
conditions modeling tumor growth with chemotaxis", arXiv:1604.00287,
https://doi.org/10.48550/arXiv.1604.00287, Section 2, Theorem 2.2. -/
theorem_wanted exists_weakSolution_of_admissibleData {M : Model} (hM : Assumptions M)
    {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ κ : ℝ, 0 < κ → ∀ muInf sigInf : ℝ → E 3 → ℝ, ∀ φ₀ σ₀ : E 3 → ℝ,
        IsAdmissibleData (M.withKappa κ) Ω T muInf sigInf φ₀ σ₀ →
        ∃ φ mu sig : ℝ → E 3 → ℝ, ∃ gφ : Fin 3 → ℝ → E 3 → ℝ,
          IsWeakSolution (M.withKappa κ) Ω T muInf sigInf φ₀ σ₀ φ mu sig ∧
          MemLqSobolev 2 1 2 T Ω mu ∧ MemLqSobolev 2 1 2 T Ω sig ∧
          (∀ i, ∀ t ∈ Ioo (0 : ℝ) T,
            IsWeakDerivOn Ω (Pi.single i 1) (φ t) (gφ i t)) ∧
          ∀ t ∈ Ioo (0 : ℝ) T,
            energy (M.withKappa κ) Ω (φ t) (sig t) (fun i => gφ i t) ≤
              C * (1 + κ * (∫ x in Ω, (σ₀ x - sigInf 0 x) ^ 2) +
                κ ^ 2 * (∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, (sigInf t x) ^ 2))

/-- **Continuous dependence and uniqueness.** Under the source's second assumption — constant
mobility, Lipschitz interpolation and a polynomial bound on the increments of `Ψ'` — two weak
solutions with the extra regularity differ by at most a constant times the difference of
their data; in particular the weak solution is unique in that class.

Source: H. Garcke and K. F. Lam, "Analysis of a Cahn–Hilliard system with non-zero Dirichlet
conditions modeling tumor growth with chemotaxis", arXiv:1604.00287,
https://doi.org/10.48550/arXiv.1604.00287, Section 2, Assumption 2 and Theorem 2.4. -/
theorem_wanted continuousDependence_of_weakSolutions {M : Model} (hM : Assumptions M)
    {Ω : Set (E 3)} (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T)
    (hD : ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ y, M.D y = D₀)
    (hh : ∃ L : ℝ, 0 ≤ L ∧ ∀ y z, |M.h y - M.h z| ≤ L * |y - z|)
    (hΨ : ∃ k₃ : ℝ, 0 ≤ k₃ ∧
      ∀ y z, |M.Ψ' y - M.Ψ' z| ≤ k₃ * (1 + |y| ^ 4 + |z| ^ 4) * |y - z|) :
    ∃ C : ℝ, 0 < C ∧
      ∀ muInf₁ sigInf₁ muInf₂ sigInf₂ : ℝ → E 3 → ℝ, ∀ φ₀₁ σ₀₁ φ₀₂ σ₀₂ : E 3 → ℝ,
        ∀ φ₁ mu₁ sig₁ φ₂ mu₂ sig₂ : ℝ → E 3 → ℝ,
        IsWeakSolution M Ω T muInf₁ sigInf₁ φ₀₁ σ₀₁ φ₁ mu₁ sig₁ →
        IsWeakSolution M Ω T muInf₂ sigInf₂ φ₀₂ σ₀₂ φ₂ mu₂ sig₂ →
        MemLqSobolev 2 3 2 T Ω φ₁ → MemLqSobolev 2 3 2 T Ω φ₂ →
        (∀ t ∈ Ioo (0 : ℝ) T, MemLp (sig₁ t) 2 (volume.restrict Ω)) →
        (∀ t ∈ Ioo (0 : ℝ) T, MemLp (sig₂ t) 2 (volume.restrict Ω)) →
        (∀ t ∈ Ioo (0 : ℝ) T,
          (∫ x in Ω, (φ₁ t x - φ₂ t x) ^ 2) + M.κ * (∫ x in Ω, (sig₁ t x - sig₂ t x) ^ 2) ≤
            C * ((∫ x in Ω, (φ₀₁ x - φ₀₂ x) ^ 2) + M.κ * (∫ x in Ω, (σ₀₁ x - σ₀₂ x) ^ 2) +
              (∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, (muInf₁ t x - muInf₂ t x) ^ 2) +
              ∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, (sigInf₁ t x - sigInf₂ t x) ^ 2)) ∧
        (muInf₁ = muInf₂ → sigInf₁ = sigInf₂ → φ₀₁ = φ₀₂ → σ₀₁ = σ₀₂ →
          ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ x ∂volume.restrict Ω, φ₁ t x = φ₂ t x)

end WantedExt.Biology.CancerGenomics.CahnHilliardNutrientDirichletWanted
