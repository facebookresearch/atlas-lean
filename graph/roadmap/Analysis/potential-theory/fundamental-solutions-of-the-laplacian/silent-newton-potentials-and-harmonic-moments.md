# When a compact source has zero exterior Newton potential

Let $R>0$, $B_R=\{x\in\mathbb R^3:|x|<R\}$, and let $f$ be a real smooth function with compact support in $B_R$. Use the sign convention $\Delta U=f$ and put

$$
 U(x)=-\frac1{4\pi}\int_{\mathbb R^3}\frac{f(y)}{|x-y|}\,dy.
$$

The following are equivalent:

1. $U(x)=0$ for all $|x|>R$.
2. $\int_{B_R} f(y)H(y)\,dy=0$ for every real harmonic polynomial $H$ in three variables, including the constant polynomial.
3. There exists $\phi\in C_c^\infty(B_R)$ such that $f=\Delta\phi$ on $\mathbb R^3$, with $\phi$ extended by zero.

In the third condition the compactly supported primitive is unique and is $U$ itself. Only harmonic polynomial moments are tested, not all polynomial moments.

## Depends on

- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact space](../../../Topology/topological-spaces/compact-space.md): compact support in the open ball means the support stays a positive distance from its boundary.
- [Free-space fundamental solution of the negative Laplacian](../green-s-identities-and-green-s-functions/free-space-fundamental-solution.md): for $n=3$ its kernel is $\Phi(z)=1/(4\pi|z|)$, and $U$ is minus the convolution $\Phi*f$.
- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): a polynomial is harmonic here when its Euclidean Laplacian is identically zero.

## Proof depends on

- [Testing the free-space fundamental solution against a Laplacian](../green-s-identities-and-green-s-functions/fundamental-solution-tested-against-a-laplacian.md)
- [The function 1/|x| is harmonic on ℝ³ away from the origin](laplacian-inv-norm-eq-zero.md)
- [Harmonic functions with the same derivatives at a point of a connected open set coincide](../regularity-of-harmonic-functions/harmonic-functions-with-equal-derivatives-at-a-point-coincide.md)

## Expansion

A good expansion links:

- a page stating that the Newton potential $U$ of a smooth compactly supported $f$ is smooth with $\Delta U=f$;
- a page on the far-field expansion of $|x-y|^{-1}$ into homogeneous harmonic polynomials of $y$, converging uniformly for $|y|\le\rho$ when $|x|\ge8\rho$;
- a page on integration by parts on $\mathbb R^3$ against a compactly supported $C^1$ function;
- a page stating that the complement of a closed ball in $\mathbb R^3$ is connected.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=263), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.1, (7.2.8), printed p. 253, for the three-dimensional free-space kernel with the sign convention of the Laplacian. The main result is derived here.
