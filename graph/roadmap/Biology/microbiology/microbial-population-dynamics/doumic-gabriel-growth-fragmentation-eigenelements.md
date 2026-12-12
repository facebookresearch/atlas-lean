# Doumic-Gabriel existence of eigenelements for the growth-fragmentation equation

The general growth–fragmentation equation has unique positive Perron eigenelements under sharp conditions on the growth and division rates near zero and infinity.

Consider the eigenproblem $\partial_x(\tau(x)N(x)) + (\lambda + \beta(x))N(x) = 2\int_x^\infty\beta(y)\kappa(x, y)N(y)\,dy$ on $(0, \infty)$ with $\tau N(0) = 0$, $N > 0$, $\int N = 1$, and the adjoint problem for $\phi$, where $\tau, \beta$ are positive continuous growth and division rates and the fragmentation kernel satisfies $\int_0^y\kappa(x, y)\,dx = 1$ and $\int_0^yx\kappa(x, y)\,dx = y/2$.

**Theorem (Doumic and Gabriel, 2010).** Under conditions on $\tau$ and $\beta$ at $0$ and at $\infty$ (in particular $1/\tau$ integrable near $0$ relative to $\beta$, and $x\beta(x)/\tau(x) \to \infty$ as $x \to \infty$, together with growth bounds on $\tau, \beta$ and regularity of $\kappa$), there exist unique $\lambda > 0$, $N > 0$ and $\phi > 0$ solving the direct and adjoint problems with normalization $\int N\phi = 1$:

$$
\exists!\,(\lambda, N, \phi), \quad \lambda > 0, \quad N, \phi > 0, \quad \int_0^\infty N = \int_0^\infty N\phi = 1.
$$

The authors show by counterexamples that the conditions at $0$ and $\infty$ cannot be removed: without them eigenelements may fail to exist.

## Depends on

None.

## Proof depends on

- [Krein–Rutman theorem](../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Banach's fixed-point theorem](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The growth–fragmentation equation and its direct and adjoint eigenproblems.
2. Truncated problems, a priori estimates and passage to the limit.
3. Existence and uniqueness of eigenelements under the conditions at 0 and infinity, and counterexamples.

## Sources

- [M. Doumic and P. Gabriel, *Eigenelements of a general aggregation-fragmentation model*, Math. Models Methods Appl. Sci. 20 (2010), 757-783](https://doi.org/10.1142/S021820251000443X)
