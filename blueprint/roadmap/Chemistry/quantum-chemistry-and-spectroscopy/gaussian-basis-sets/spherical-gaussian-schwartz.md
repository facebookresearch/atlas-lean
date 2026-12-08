# Spherical Gaussian-type orbitals with an even radial power are Schwartz

Let `A` be a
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
The Schwartz property is not taken from the source.
