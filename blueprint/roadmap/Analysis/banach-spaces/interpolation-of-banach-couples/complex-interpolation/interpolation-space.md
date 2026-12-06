# Complex interpolation spaces

For a compatible complex Banach couple $(A_0,A_1)$ and real $0<\theta<1$, let
$E_\theta:\mathcal F(A)\to A_0+A_1$ be the complex-linear evaluation map
$f\mapsto f(\theta)$. The interpolation space $[A_0,A_1]_\theta$ is its range with norm
$\|a\|_\theta=\inf_{E_\theta f=a}\|f\|_{\mathcal F(A)}$. The map
$[f]\mapsto E_\theta f$ identifies $\mathcal F(A)/\ker E_\theta$ linearly and isometrically
with that range equipped with the quotient norm.

## Construction

Three-lines, using the contractive inclusions $A_j\to A_0+A_1$, gives
$\|E_\theta f\|_{A_0+A_1}\le\|f\|_{\mathcal F(A)}$. Thus the kernel is closed, and the
quotient norm and the norm displayed on the range are the same infimum.

## Depends on

- [Calderón’s strip-function space](strip-function-space.md)
- [The sum norm of a Banach couple](../banach-couple-sum.md)

## Proof depends on

- [Hadamard three-lines inequality in a normed complex space](three-lines.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [checked edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), definition before Theorem 4.1.2, printed p. 88.
