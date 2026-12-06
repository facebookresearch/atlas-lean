# Variational existence and uniqueness for the Dirichlet p-Laplacian

For every $1 < p < \infty$, the nonlinear Dirichlet $p$-Laplacian problem has a unique weak solution in $W^{1,p}_0(U)$, realized as the unique global minimizer of the strictly convex $p$-Dirichlet energy.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set, let $1 < p < \infty$ with conjugate exponent $p' = p / (p - 1)$, and let $f \in W^{-1,p'}(U) = (W^{1,p}_0(U))'$. Consider the energy functional $I : W^{1,p}_0(U) \to \mathbb{R}$ given by

$$
I[w] = \frac{1}{p} \int_U |Dw|^p\,dx - \langle f, w \rangle.
$$

Then:

1. $I$ is coercive, strictly convex, and weakly lower semicontinuous on the reflexive Banach space $W^{1,p}_0(U)$, so $I$ attains a unique minimizer $u \in W^{1,p}_0(U)$;
2. $u$ is the unique weak solution in $W^{1,p}_0(U)$ of the Euler–Lagrange quasilinear PDE $-\operatorname{div}(|Du|^{p-2} Du) = f$, meaning

$$
\int_U |Du|^{p-2} Du \cdot Dv\,dx = \langle f, v \rangle \qquad \text{for all } v \in W^{1,p}_0(U).
$$

The proof uses Poincaré's inequality on $W^{1,p}_0(U)$ and Young's inequality for coercivity, reflexivity of $W^{1,p}_0(U)$ ($1 < p < \infty$) to extract a weakly convergent minimizing sequence, convexity of $z \mapsto |z|^p$ for weak lower semicontinuity and strict convexity for uniqueness, and Gateaux differentiation of $I[u + t v]$ at $t = 0$ for equivalence with the weak Euler–Lagrange equation.

## Depends on

- [Zero-boundary Sobolev space W^{k,p}_0(U) and its dual W^{-1,p'}(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Sobolev norm `‖f‖_{W^{k,p}(U)}`](../../../function-spaces/sobolev-classes-on-space-time-cylinders/sobolev-norm.md)

## Proof depends on

- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Poincaré inequality on W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/poincare-inequality-for-w1p0.md)
- [Zero-boundary Sobolev space W^{k,p}_0(U) and its dual W^{-1,p'}(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)

## Sources

- [P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation*, SpringerBriefs in Mathematics, Springer, 2019](https://doi.org/10.1007/978-3-030-14501-9), Chapter 2, Sections 2.1–2.2, pp. 11–18.
- [E. Zeidler, *Nonlinear Functional Analysis and Its Applications II/B: Nonlinear Monotone Operators*, Springer, 1990](https://doi.org/10.1007/978-1-4612-0985-0), Chapter 26, Section 26.2, Theorem 26.A and Example 26.2, pp. 554–565.
