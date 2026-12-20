# Harmonic polynomials from local disk energies

Let $u$ be a real harmonic polynomial on the plane and suppose its complex gradient $P=u_x-iu_y$ has degree at most $N$, where $N\ge0$ is known. At a labeled center $c\in\mathbb C$ and squared radius $s>0$ the observation is the mean Dirichlet energy

$$D_P(c,s)=\frac{1}{\pi s}\int_{|z-c|<\sqrt{s}} |\nabla u(z)|^2\,dA(z).$$

Only this real scalar is observed; neither a boundary trace nor an angular Fourier coefficient is supplied. The center set $C$ identifies **every** such gradient up to a single constant phase from all its radius readings if and only if the only real harmonic polynomial of degree at most $N$ vanishing at every point of $C$ is zero. In fact, $N+1$ distinct positive radii per center suffice in place of all radii. Once $P$ is known, the ambiguity in $u$ consists exactly of taking the real part of a primitive of $e^{i\gamma}P$ and adding a real constant. No unknown motion of the centers is allowed.

## Depends on

- [Analyticity of the complex gradient of a harmonic function](../../../potential-theory/harmonic-functions-in-the-plane/analyticity-of-the-complex-gradient.md): the complex gradient $P=u_x-iu_y$.

## Proof depends on

- [Continuous partial derivatives satisfying the Cauchy–Riemann equations give complex differentiability](../../cauchy-theory/cauchy-riemann-equations/cauchy-riemann-sufficient-condition.md): $P$ is a polynomial in $z$ alone.
- [Mean-value property of harmonic functions, and its converse](../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): a harmonic polynomial has disk mean equal to its value at the center.

## Expansion

- The disk average of a polynomial in $z,\bar z$ as a finite sum of iterated Laplacians at the center, so that the energy is a polynomial of degree at most $N$ in $s$.
- A real harmonic polynomial of degree at most $N$ is the real part of a holomorphic polynomial of degree at most $N$, and has no mixed monomials $z^j\bar z^l$ with $j,l\ge1$.
- A polynomial of degree at most $N$ is determined by its values at $N+1$ distinct points.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=237), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.4.1, (6.4.3)–(6.4.10), printed p. 227, for polar separation and the regular harmonic expansion in the disk.

The main result is derived here.
