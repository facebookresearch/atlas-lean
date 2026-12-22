# Dirichlet uniqueness from decay at infinity

Let $\Omega\subset\mathbb R^n$ be an unbounded domain, $n\ge1$. Suppose $u,v\in C^2(\Omega)\cap C(\overline\Omega)$ are real harmonic functions with the same values on $\partial\Omega$. Suppose also that both tend to zero as $|x|\to\infty$ in $\Omega$. Then $u=v$ on $\overline\Omega$.

The decay condition is a limit over the whole domain: for each $\varepsilon>0$ the absolute values are below $\varepsilon$ outside some ball. This is uniqueness within that class, not existence for prescribed boundary values.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md): $u$ and $v$ are $C^2$ in $\Omega$ and the sum of their pure second derivatives vanishes there.
- [Laplacian on a vector space as a sum of second directional derivatives](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian-vector-space.md): harmonicity means that the Euclidean Laplacian, the sum of coordinate second derivatives, vanishes in the interior.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): continuity on the closure gives classical boundary values, including where an artificial sphere meets the boundary.

## Proof depends on

- [Weak maximum principle for harmonic functions](exists-mem-frontier-is-max-on-of-harmoni.md): fix $y\in\Omega$ and apply the bounded-domain maximum principle to $u-v$ on $\Omega\cap B(0,R)$ for $R>|y|$. The difference is zero on the original boundary and is uniformly small on the new spherical boundary for large $R$.
- [Weak minimum principle for harmonic functions](exists-mem-frontier-is-min-on-of-harmoni.md): the bounded-domain minimum principle gives the opposite bound on the same truncation. Both bounds tend to zero at the fixed point.

## Related topics

- [Uniqueness for the Dirichlet problem for Poisson's equation](eq-on-closure-of-neg-laplacian-eq.md): on a bounded domain the common-source Dirichlet uniqueness result needs no condition at infinity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=267), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §7.2.6, Theorem 7.2.6(ii), p. 257, and its proof by truncation, including (7.2.15), p. 258. The bounded maximum and minimum principles are Theorem 7.2.5(i), p. 257.
