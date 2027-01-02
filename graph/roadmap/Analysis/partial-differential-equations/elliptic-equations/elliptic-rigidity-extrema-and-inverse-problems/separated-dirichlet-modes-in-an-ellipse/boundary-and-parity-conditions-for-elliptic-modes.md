# Boundary and parity conditions for elliptic modes

Let $0<c<a$ and suppose $u=S(\sigma)T(\tau)$ is a nonzero separated Dirichlet eigenfunction, $-\Delta u=\lambda u$, of the ellipse with semimajor axis $a$ and focal parameter $c$, where $u$ is twice continuously differentiable in the open ellipse, continuous up to its boundary, and vanishes on it. Then $S(\sigma_0)=0$, where $\cosh\sigma_0=a/c$. With $k$ the separation constant, the solution $S$ of the radial equation $S''+(\lambda c^2\sinh^2\sigma-k)S=0$ extends to an even or an odd function of $\sigma$, that is, $S(-\sigma)=\pm S(\sigma)$; hence $S^{\prime}(0)=0$ in the even case and $S(0)=0$ in the odd case. The half-turn condition on $T$ takes the form $T(\tau+\pi)=\pm T(\tau)$. These are necessary conditions on an eigenfunction, not a sufficient test for a mode.

## Depends on

- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Elliptic coordinates for planar Laplace problems](elliptic-coordinates-for-planar-laplace-problems.md)
- [Partial derivative along a coordinate axis](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Separated equations for the elliptic drum](separated-equations-for-the-elliptic-drum.md): For a nonzero product, vanishing on the outer ellipse forces the radial value there to be zero. At the focal segment differentiate the even extension at zero or evaluate the odd extension there. These are separate from the angular half-turn condition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=389), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, Example 13.3.3(b), conditions following (13.3.3)–(13.3.4), p. 379; §6.3.4, coordinate curves after (6.3.10), p. 224.
