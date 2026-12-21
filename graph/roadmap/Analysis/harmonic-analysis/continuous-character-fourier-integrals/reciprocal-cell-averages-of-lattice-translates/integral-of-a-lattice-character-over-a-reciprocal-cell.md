# Integral of a lattice character over a reciprocal cell

Let $E$ be an invertible real $n\times n$ matrix, $n\ge1$, and let $\Gamma=E\mathbb Z^n$. Use angular frequencies: $\Gamma^*=\{k\in\mathbb R^n:k\cdot\ell\in2\pi\mathbb Z\text{ for all }\ell\in\Gamma\}$. Write $Q=E(0,1)^n$ and $Q^*=(2\pi E^{-T})(0,1)^n$ for the cells associated with these reciprocal bases. Bars on cells denote Lebesgue volume. The cell volumes satisfy $|Q||Q^*|=(2\pi)^n$. For each $\ell\in\Gamma$,

$$\int_{Q^*}e^{-ik\cdot\ell}\,dk=\begin{cases}|Q^*|,&\ell=0,\\0,&\ell\ne0.\end{cases}$$

The integration region is a reciprocal basis cell, not a unit-volume cell unless its volume happens to be one.

## Depends on

- [Lattice spanned by a basis matrix](../../../../Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/point-groups-and-crystal-tensors/lattice-symmetries/basis-lattice.md): the columns of $E$ generate the direct lattice $E\mathbb Z^n$.
- [Dual lattice](../../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the linked dual pairs integrally without $2\pi$. Multiplying that dual by $2\pi$ gives the angular-frequency lattice used here.
- [Exponential characters are continuous](../../fourier-series/exp-char-continuous.md)
- [Determinant of a linear map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): with $k=2\pi E^{-T}\theta$ the volume factor is $(2\pi)^n/|\det E|$. Thus the cell volumes are reciprocal up to $(2\pi)^n$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): for $\ell=Em$ the phase is $-2\pi i\,\theta\cdot m$. Integrate one coordinate at a time over the unit cube.
- [Integral of a Fourier character](../../fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): each factor is the mean of an integer character on a circle of period one. It vanishes at a nonzero index; all factors are one for the zero vector.
- [Fourier monomials are orthonormal on the unit torus](../../../../Physics/quantum-field-theory/free-scalar-field/fourier-monomial-orthonormality.md): after the change of variables, compare the character of index $m$ with the constant character. The integral over the open unit cube equals the normalized torus integral because the omitted faces have measure zero. Restoring the Jacobian gives $|Q^*|$ times the Kronecker delta.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=183), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.B, Definition 4.B.3 and (4.B.9), p. 171, and the character integral and reciprocal volume in the proof of Theorem 4.B.1, p. 173. Ivrii displays the character mean and reciprocal volume on p. 173; the coordinate computation above verifies those identities. For the half-open cube realization of the unit-torus integral see pinned Mathlib’s [integral over a unit cube](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L198-L205).

## Related topics

- [Volume of the reciprocal primitive cell](../../../../Geometry/discrete-geometry/part-02/reciprocal-lattices-and-brillouin-zones/volume-parallelepiped-reciprocal.md): the three-dimensional volume formula in the same angular-frequency convention.
