# Ordinary Bessel side condition for a cylinder mode

For a nonzero regular Dirichlet Helmholtz mode in a solid cylinder of radius $a>0$ and height $b>0$, fix an axial sine mode $m\ge1$ and an angular mode of integer order $\ell\ge0$. Put $\lambda=\omega^2-(\pi m/b)^2$. The transverse energy is positive. The regular radial factor is proportional to $J_\ell(\sqrt\lambda\,r)$, with

$$r^2R''+rR'+(\lambda r^2-\ell^2)R=0\quad(0<r<a),\qquad J_\ell(a\sqrt\lambda)=0.$$

The zero condition comes from the homogeneous side data; the axis selects the regular solution instead of imposing another Dirichlet condition.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Bessel function of the first kind](../bessel-j.md)
- [Partial derivative along a coordinate axis](../../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv.md)

## Proof depends on

- [Axial separation energy in the Dirichlet cylinder](axial-separation-energy-in-the-dirichlet-cylinder.md): use the transverse energy after subtracting the axial eigenvalue from the Helmholtz energy.

## Expansion

Attach the regular-at-zero solution classification for the ordinary Bessel equation and exclusion of a nonzero Dirichlet disk mode at nonpositive transverse energy as used in §§8.2.1–2, pp. 274–275.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=285), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §8.2.1, (8.2.2)–(8.2.5), pp. 274–275, and §8.2.2, (8.2.7)–(8.2.9), its return to (8.2.4) and the assertion excluding nonpositive transverse energy, p. 275. Exercise 8.2.1 assigns details after that assertion.
