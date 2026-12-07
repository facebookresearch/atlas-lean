/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.Analysis.PDE.PoissonDirichlet

@[expose] public section

namespace MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)

/-- The Cartesian shell degree of the angular exponents `(aₓ, aᵧ, a_z)`. -/
def cartesianShellDegree (a : Fin 3 → ℕ) : ℕ := ∑ i, a i

/-- For `α > 0`, the Cartesian Gaussian primitive centred at `A` with angular exponents `a`:
`∏ i, (rᵢ - Aᵢ) ^ aᵢ * exp (-α * ‖r - A‖²)`. -/
noncomputable def cartesianGaussianPrimitive (α : ℝ) (A : E 3) (a : Fin 3 → ℕ)
    (r : E 3) : ℝ :=
  (∏ i, (r i - A i) ^ a i) * Real.exp (-α * ‖r - A‖ ^ 2)

/-- A fixed finite linear combination of primitives sharing the centre `A` and angular part `a`.
The intended Gaussian contraction has `K ≥ 1` and strictly positive exponents `α k`. -/
noncomputable def contractedCartesianGaussian (K : ℕ) (c α : Fin K → ℝ) (A : E 3)
    (a : Fin 3 → ℕ) (r : E 3) : ℝ :=
  ∑ k, c k * cartesianGaussianPrimitive (α k) A a r

/-- Every contracted Cartesian Gaussian with finitely many, at least one, primitives, real
coefficients and positive exponents is a Schwartz function and belongs to `H¹(ℝ³)`. The common
centre and angular part give shell degree `cartesianShellDegree a = aₓ + aᵧ + a_z`.
Distinct exponents, normalization, nonzero contractions and linear independence of a family
are not assumed. Cartesian shell degree is a label, not a claim that each Cartesian monomial
is an angular-momentum eigenfunction.

For spherical Gaussian-type orbitals, a homogeneous harmonic polynomial `P` of degree `ℓ`
represents the solid harmonic `‖r - A‖^ℓ * Y_{ℓm}`. Homogeneity is `P.IsHomogeneous ℓ`, and
harmonicity is the vanishing polynomial Laplacian `∑ i, pderiv i (pderiv i P) = 0`.
When `n - 1 - ℓ = 2*j`, with `j : ℕ`, the orbital is
`N * ‖r - A‖^(2*j) * P(r - A) * exp (-ζ * ‖r - A‖²)` and is Schwartz.
Here `ζ > 0` is the positive orbital-exponent convention, as for the primitive exponent `α`.
The `n = 2`, `ℓ = 0` example, with centre zero and constant factor `N * Y₀₀ = 1`, is
`‖r‖ * exp (-ζ * ‖r‖²)`; it is not differentiable at zero and has no Schwartz representative.

Sources: Cao et al., *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119
(2019), Appendix A, Eqs. (88)–(90) of https://arxiv.org/abs/1812.09976v2,
https://doi.org/10.1021/acs.chemrev.8b00803; Tamayo-Mendoza et al., *Automatic Differentiation
in Quantum Chemistry with Applications to Fully Variational Hartree–Fock*, ACS Cent. Sci. 4
(2018), section “Fully Variational Hartree–Fock”, parameters (i)–(iv),
https://doi.org/10.1021/acscentsci.7b00586. -/
public theorem_wanted contractedCartesianGaussian_mem_schwartz_memH1On
    (K : ℕ) (hK : 1 ≤ K) (c α : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (A : E 3) (a : Fin 3 → ℕ) :
    ((∃ f : SchwartzMap (E 3) ℝ,
      (f : E 3 → ℝ) = contractedCartesianGaussian K c α A a) ∧
      MemH1On Set.univ (contractedCartesianGaussian K c α A a)) ∧
    (∀ (ζ : ℝ), 0 < ζ → ∀ (N : ℝ) (j ℓ : ℕ) (P : MvPolynomial (Fin 3) ℝ),
      P.IsHomogeneous ℓ → (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0 →
      ∃ f : SchwartzMap (E 3) ℝ,
        (f : E 3 → ℝ) = fun r =>
          N * ‖r - A‖ ^ (2 * j) * MvPolynomial.eval (fun i => (r - A) i) P *
            Real.exp (-ζ * ‖r - A‖ ^ 2)) ∧
    (∀ (ζ : ℝ), 0 < ζ →
      (¬ DifferentiableAt ℝ (fun r : E 3 => ‖r‖ * Real.exp (-ζ * ‖r‖ ^ 2)) 0) ∧
      ¬ ∃ f : SchwartzMap (E 3) ℝ,
        (f : E 3 → ℝ) = fun r => ‖r‖ * Real.exp (-ζ * ‖r‖ ^ 2))

end MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted
