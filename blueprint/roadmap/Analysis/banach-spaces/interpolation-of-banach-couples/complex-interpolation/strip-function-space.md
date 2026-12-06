# Calderón’s strip-function space

Let $(A_0,A_1)$ be a compatible complex Banach couple: the two spaces are continuously
and injectively embedded in one Hausdorff topological vector space. The space
$\mathcal F(A)$ consists of functions on the closed strip $0\le\operatorname{Re}z\le1$
that are bounded and continuous with values in the normed sum $A_0+A_1$ and
holomorphic in the interior. For $j=0,1$ the trace $t\mapsto f(j+it)$ takes values in
$A_j$, is continuous in the $A_j$-norm, and tends to zero in that norm as $|t|\to\infty$.
The norm is $\max_{j=0,1}\sup_{t\in\mathbb R}\|f(j+it)\|_{A_j}$.

## Construction

The boundary norm is finite by continuity and vanishing at infinity. The inclusions
$A_j\to A_0+A_1$ have norm at most one. Three-lines in the normed sum gives
$\|f(z)\|_{A_0+A_1}\le\|f\|_{\mathcal F(A)}$ on the whole strip, so zero boundary
norm implies $f=0$.

## Depends on

- [Compatible Banach couples](../compatible-banach-couple.md)
- [The sum norm of a Banach couple](../banach-couple-sum.md)

## Proof depends on

- [Hadamard three-lines inequality in a normed complex space](three-lines.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [checked edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), §4.1 definition of F(A), printed p. 87.
