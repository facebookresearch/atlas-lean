# One-term Weyl counting error on a cube

For each integer $d\ge2$ there are constants $C_d,L_d>0$ with the following property. Let $Q$ be an open axis-parallel cube in $\mathbb R^d$ of side length $s>0$, and let $\lambda>0$ satisfy $s^2\lambda\ge L_d$. Write $N_b(Q;\lambda)$ for the number of eigenvalues strictly below $\lambda$, with multiplicity, of the variational Dirichlet ($b=D$) or Neumann ($b=N$) Laplacian $-\Delta$ on $Q$. For Neumann conditions the energy $\int_Q|\nabla u|^2\,dx$ has form domain $H^1(Q)$, consisting of square-integrable functions with square-integrable weak gradient. With $\omega_d$ the Lebesgue volume of the Euclidean unit ball, either choice of $b$ satisfies

$$
\left|N_b(Q;\lambda)-\frac{\omega_d}{(2\pi)^d}s^d\lambda^{d/2}\right|\le C_d s^{d-1}\lambda^{(d-1)/2}.
$$

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [Dirichlet spectrum of an open set](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Semiclassical counting coefficient](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/semiclassical-counting-coefficient.md)

## Proof depends on

- [Strict orthant counts for the Laplacian on a box](strict-box-orthant-count.md)
- [Lattice-point count of a dilate with boundary error](../../../Geometry/discrete-geometry/part-01/lattice-points-in-dilated-regions/lattice-point-count-asymptotics.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto online textbook, snapshot of 7 June 2021 (PDF © 2026), Theorem 13.2.4, (13.2.7), and the preceding leading-coefficient calculation, p. 366; the eigenvalue scaling follows from (13.2.4) and (13.2.6), p. 364.
