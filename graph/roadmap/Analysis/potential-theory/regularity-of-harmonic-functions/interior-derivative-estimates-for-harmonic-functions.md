# Interior derivative estimates for harmonic functions

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be an open set and let $u \in C^2(\Omega)$ be harmonic on
$\Omega$. Let $x \in \Omega$ and $r > 0$ be such that the closed ball $\overline{B}_r(x)$ is contained in
$\Omega$. Then for every multi-index $\alpha \in \mathbb{N}_0^n$ of order $k = |\alpha| \ge 1$,

$$|\partial^\alpha u(x)| \le \frac{n^k e^{k-1} k!}{r^k} \max_{\overline{B}_r(x)} |u|.$$

For $k = 1$ this reads $|\partial_i u(x)| \le \frac{n}{r} \max_{\overline{B}_r(x)} |u|$ for $1 \le i \le n$.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Harmonic functions are smooth](harmonic-functions-are-smooth.md): the partial derivatives $\partial^\alpha u$ of every order exist and are continuous.
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): the coordinate derivatives iterated in $\partial^\alpha$.

## Proof depends on

- [Mean-value property of harmonic functions, and its converse](../maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): applied to the harmonic functions $\partial^\beta u$.
- [Harmonic functions are smooth](harmonic-functions-are-smooth.md)
- [Stokes’ theorem for a smooth manifold with boundary](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/stokes-theorem-on-manifolds-with-boundary/stokes-for-a-smooth-manifold-with-boundary.md): the divergence theorem on the closed ball turns the volume integral of a coordinate derivative into the boundary flux in Theorem 2.7.
- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): for smooth functions the partial derivatives commute with the Laplacian.

## Sources

- J. K. Hunter, *Notes on Partial Differential Equations*, lecture notes, University of California, Davis (revised 2014), Theorem 2.7 (the case $k = 1$) and Theorem 2.9, §2.2, p. 23, [author's copy](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf).
