# A smooth real hypersurface as a graph over its tangent plane

Let $V\subseteq\mathbb C^n$ be open, $n\ge1$, let $r:V\to\mathbb R$ be smooth, and let $p\in V$ with $r(p)=0$ and $dr(p)\ne0$. Write $z_j=x_j+iy_j$ and $r_{z_j}=\frac12(\partial_{x_j}r-i\,\partial_{y_j}r)$, and let $N\in\mathbb C^n$ have the entries $N_j=\overline{r_{z_j}(p)}$, so that $N\ne0$ and $dr(p)v=2\operatorname{Re}\sum_jr_{z_j}(p)v_j$ for $v\in\mathbb C^n$.

There is a unitary matrix $Q$ with $QN=-i\lvert N\rvert e_n$. For every such $Q$ write $(z,w)\in\mathbb C^{n-1}\times\mathbb C$ for the coordinates $Q(\zeta-p)$ of a point $\zeta$, and $w=u+iv$. Then there are open sets $A\subseteq\mathbb C^{n-1}\times\mathbb R$ containing $0$ and an open interval $B\ni0$, with the box $A\times B$ (in the coordinates $(z,u)$ and $v$) contained in the image of $V$, and a smooth function $\varphi:A\to B$ with $\varphi(0)=0$ and $d\varphi(0)=0$, such that for $(z,u)\in A$ and $v\in B$:

1. $r=0$ if and only if $v=\varphi(z,u)$;
2. $r<0$ if and only if $v>\varphi(z,u)$, and $r>0$ if and only if $v<\varphi(z,u)$.

So near $p$ the set $\{r=0\}$ is the graph $\operatorname{Im}w=\varphi(z,\operatorname{Re}w)$, and the side $\{r<0\}$ is the side where $\operatorname{Im}w$ is larger. The coordinate change $\zeta\mapsto Q(\zeta-p)$ is a biholomorphic affine map of $\mathbb C^n$.

## Depends on

- [Is Local Defining Function](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/is-local-defining-function.md), for a defining function with nonzero differential
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md), for every order $k$, with one real equation in the variable $v$
- An orthonormal family in a finite-dimensional inner product space extends to an orthonormal basis (`Orthonormal.exists_orthonormalBasis_extension` in Mathlib), for the unitary matrix $Q$
- The chain rule for the composition with an affine map (`HasFDerivAt.comp` in Mathlib)

## Expansion

Compare the statement with Proposition 2.3.3 of the book cited below.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §2.3, Proposition 2.3.3, pp. 65–66: background, for the graph representation.
- The statement in this form and its proof are derived here.
