# Harmonic functions of polynomial growth on $\mathbb{R}^n$ are polynomials

Let $n \ge 1$ and let $u \in C^2(\mathbb{R}^n)$ satisfy $\Delta u = 0$ on $\mathbb{R}^n$. Suppose there are a
nonnegative growth exponent $N$ and a constant $C$ such that

$$|u(x)| \le C \, (1 + |x|^N) \qquad \text{for every } x \in \mathbb{R}^n.$$

Then $u$ is a polynomial in $x_1, \dots, x_n$ of degree at most $N$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): applied along lines, a function whose derivatives of order greater than $N$ vanish is a polynomial of degree at most $N$.

## Related topics

- [Interior derivative estimates for harmonic functions](interior-derivative-estimates-for-harmonic-functions.md): estimates in terms of the supremum on a ball.
- [Liouville's theorem for bounded harmonic functions on $\mathbb{R}^n$](liouville-theorem-for-bounded-harmonic-functions.md): the case of bounded functions.

## Sources

- B. K. Driver, *Analysis Tools with Applications*, lecture notes, University of California, San Diego (2003), Corollary 43.17 (Liouville's theorem), §43.1, statement p. 909, proof p. 910, [author's copy, part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf).
