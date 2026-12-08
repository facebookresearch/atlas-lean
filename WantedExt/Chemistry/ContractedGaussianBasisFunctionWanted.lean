/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted

/-- **Spherical Gaussian-type orbitals with an even radial power are Schwartz.** Let `A` be a
centre in `ℝ³`, `ζ > 0`, `N` real, `j : ℕ`, and let `P` be a real polynomial in three variables
that is homogeneous of degree `ℓ` with vanishing polynomial Laplacian
`∑ i, pderiv i (pderiv i P) = 0`, so that `P (r - A)` is a solid harmonic. Then the orbital
`r ↦ N * ‖r - A‖^(2*j) * P (r - A) * exp (-ζ * ‖r - A‖²)` is a Schwartz function on `ℝ³`.

The equality holds at every point, the centre included, and the centre `A` is arbitrary. The
proved
`Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis.spherical_schwartz_of_isHomogeneous`
is origin-centred and gives a Schwartz function that agrees with the orbital, written with the
normalized angular factor `P (r / ‖r‖)`, away from zero only.

Source for the orbital's form, `N r^(n-1) exp (-ζ r²) Y_{ℓm}` with `n - 1 - ℓ = 2 j`: Cao et al.,
*Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019), Appendix A,
Eq. (88) of https://arxiv.org/abs/1812.09976v2, https://doi.org/10.1021/acs.chemrev.8b00803.
The Schwartz property is not taken from the source. -/
public theorem_wanted sphericalGaussian_schwartz (A : EuclideanSpace ℝ (Fin 3)) (ζ : ℝ)
    (hζ : 0 < ζ) (N : ℝ) (j ℓ : ℕ) (P : MvPolynomial (Fin 3) ℝ) (hP : P.IsHomogeneous ℓ)
    (hharm : (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) = 0) :
    ∃ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℝ,
      (f : EuclideanSpace ℝ (Fin 3) → ℝ) = fun r =>
        N * ‖r - A‖ ^ (2 * j) * MvPolynomial.eval (fun i => (r - A) i) P *
          Real.exp (-ζ * ‖r - A‖ ^ 2)

end MathlibExt.Chemistry.ContractedGaussianBasisFunctionWanted
