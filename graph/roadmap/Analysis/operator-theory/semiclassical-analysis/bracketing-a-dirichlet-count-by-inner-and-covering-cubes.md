# Bracketing a Dirichlet count by inner and covering cubes

Let $\Omega\subset\mathbb R^d$ be a bounded domain. Cover its closure by a finite union of closed cubes with pairwise disjoint interiors, as in a cubical grid. Write $\mathcal C$ for the covering family and $\mathcal I$ for the cubes lying completely inside $\Omega$. On a cube $B$, use its interior for the Laplace eigenvalue problem. Write $N_D$ and $N_N$ for the number of Dirichlet and Neumann eigenvalues of $-\Delta$ strictly below a given threshold, counted with multiplicity.

For $\Lambda>0$ the Dirichlet count of the domain is bounded on opposite sides by two different cube counts:

$$\sum_{B\in\mathcal I} N_D(B,\Lambda)\ \le\ N_D(\Omega,\Lambda)\ \le\ \sum_{B\in\mathcal C}N_N(B,\Lambda).$$

The lower sum imposes zero trace on every inner-cube face and discards boundary cubes. The upper sum keeps the boundary cubes and allows independent functions on neighboring cubes: no matching across faces is imposed. In particular each cube in the upper sum contributes its Neumann constant mode.

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md): the inequality at the spectral threshold is strict, including for repeated eigenvalues.
- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md): Dirichlet energy is taken on the closure of compactly supported smooth functions in the first Sobolev norm.
- [Sobolev space $H^1(U)$](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): the Neumann form uses the whole first Sobolev space on each cube, without a trace condition.
- [Rayleigh quotient](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/rayleigh-quotient.md): the energy-to-mass ratio compares the integral of the squared gradient to the squared integral norm.

## Proof depends on

- [Smooth test functions](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/smooth-test-space.md): a compactly supported smooth test inside an inner cube extends by zero. Approximation in the energy norm carries this isometric inclusion to the zero-trace space; different cube interiors give additive energies and masses.
- [Variational Eigenvalue antitone](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/variational-laplace-eigenvalues-on-riemannian-ma/variational-eigenvalue-antitone.md): enlarging the trial space lowers its min–max levels, hence raises its strict count. In the upper comparison first extend a zero-trace function on the domain by zero, then restrict to the cubes; this preserves mass and total energy while placing it in the larger space where traces need not match.

## Expansion

Attach the strict-index characterization for the Dirichlet energy and the separated cube eigenbases used to add the independent Dirichlet and Neumann counts (Ivrii, Corollary 13.1.5, p. 361, with (13.2.1)–(13.2.2) and Definition 13.2.1, pp. 363–364; the box eigenfunctions (13.2.3)–(13.2.6), p. 364, whose verification is posed as an exercise in Exercise 13.2.1, p. 364).

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=378), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.2.3, Figure 13.2 and the two form-domain comparisons leading to (13.2.9)–(13.2.10), pp. 367–368, in the proof of Theorem 13.2.5. See §13.2.1, Definition 13.2.1, (13.2.1)–(13.2.2), pp. 363–364, for strict counting, and §13.2.2, (13.2.3)–(13.2.6), p. 364, for the two cube boundary conditions, whose eigenfunctions are posed as an exercise in Exercise 13.2.1, p. 364.
