# Dirichlet heat energy identity

For a bounded smooth open set Omega and initial data u0∈L2(Omega), its Dirichlet heat
evolution satisfies $\frac12\|u(T)\|_2^2+\int_0^T\|\nabla
u(t)\|_2^2dt=\frac12\|u_0\|_2^2$ for every T>0.

## Proof sketch

Use the self-adjoint Laplacian evolution. For positive times, Green’s formula and
differentiation of the squared L2 norm give the identity on [epsilon,T]; let epsilon
decrease to zero using continuity at the initial datum and monotone convergence of the
energy integral.

## Depends on

- [The self-adjoint Dirichlet Laplacian](dirichlet-laplacian-self-adjoint.md)

## Proof depends on

- [Smoothing for self-adjoint monotone evolution](../../operator-theory/linear-monotone-evolution/self-adjoint-semigroup-smoothing.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem 10.1, equation (6) and proof, printed pp. 326–328.
