# Negative curvature of nonconstant periodic data

Let $d\ge1$ and let $g:\mathbb R^d\to\mathbb R$ be a nonconstant $C^2$ function invariant under translations by $\mathbb Z^d$. Then

$$
\min_{y\in[0,1]^d}\lambda_{\min}(D^2g(y))
=\min_{y\in[0,1]^d,\ |v|=1} v^{\mathsf T}D^2g(y)v<0.
$$

Both minima are attained, and a minimizing pair on the right has $v$ an eigenvector for the displayed minimum.

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Smallest eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/lambda-min.md)

## Proof depends on

- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): use the real symmetric case.
- A continuous real function on a nonempty compact set attains its minimum.
- A differentiable function with nonnegative derivative on an interval is nondecreasing.

## Expansion

Check the Hessian and eigenvalue conventions. Test each coordinate line under the contrary assumption that the Hessian is positive semidefinite everywhere.

## Sources

The argument uses the real spectral theorem and periodicity.
