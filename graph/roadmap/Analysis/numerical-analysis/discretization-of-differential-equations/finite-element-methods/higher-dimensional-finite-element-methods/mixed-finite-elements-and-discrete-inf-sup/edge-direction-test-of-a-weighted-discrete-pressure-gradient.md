# Edge-direction test of a weighted discrete pressure gradient

Let $d\in\{2,3\}$ and let $\Omega\subset\mathbb R^d$ be a bounded open polytope that is a connected Lipschitz domain. Fix an integer $k\ge 3$ and a shape bound $\sigma\ge 1$. Let $\mathcal T_h$ be a conforming partition of $\overline\Omega$ into finitely many closed nondegenerate $d$-simplices. Each simplex $T$ has at least one vertex in $\Omega$ and satisfies $h_T/\rho_T\le\sigma$, where $h_T$ is its diameter and $\rho_T$ its inradius. Put $h=\max_T h_T$.

Write $\mathcal P_r(T)$ for real polynomials of total degree at most $r$ on $T$. Use the spaces

$$
\begin{aligned}
V_h&=\{v\in H^1_0(\Omega;\mathbb R^d)\cap C^0(\overline\Omega;\mathbb R^d):
  v|_T\in\mathcal P_k(T)^d\text{ for every }T\},\\
Q_h&=\left\{q\in C^0(\overline\Omega;\mathbb R):
  q|_T\in\mathcal P_{k-1}(T)\text{ for every }T,\quad \int_\Omega q\,dx=0\right\}.
\end{aligned}
$$

For $q\in Q_h$ define the nonnegative quantity $D(q)$ by

$$
D(q)^2=\sum_{T\in\mathcal T_h}h_T^2\|\nabla(q|_T)\|_{L^2(T)}^2.
$$

Let $\varphi_i$ be the continuous piecewise affine hat function equal to one at the vertex $x_i$ and zero at the other vertices. For each $T$, let $\mathcal E(T)$ consist of the edges of $T$ with at least one endpoint in $\Omega$. Take each such edge once, in either orientation, and set $a_{ij}=x_j-x_i$. Define the test field on each simplex by

$$
v_h|_T=-\sum_{[x_i,x_j]\in\mathcal E(T)}
\varphi_i\varphi_j\,a_{ij}\bigl(a_{ij}\cdot\nabla(q|_T)\bigr).
$$

These pieces define a field $v_h\in V_h$. There are constants $c,C>0$ depending only on $d,k,\sigma$ such that for every such mesh and every $q\in Q_h$,

$$
\int_\Omega q\,\operatorname{div}v_h\,dx\ge cD(q)^2,
\qquad \|\nabla v_h\|_{L^2(\Omega)}\le C D(q).
$$

The gradient of a vector field has the Frobenius norm. When $D(q)=0$ the test field is zero.

## Depends on

- [Bounded Lipschitz domain](../../../../../partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md) and [the zero-trace Sobolev space](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Simplicial Lagrange spaces](../lagrange-elements-and-bramble-hilbert/simplicial-lagrange-finite-elements.md) and [shape-regular triangulations](../lagrange-elements-and-bramble-hilbert/shape-regular-triangulation-and-affine-scaling.md)
- [Hat functions and tangential edge bubbles](divergence-moments-of-tangential-edge-bubbles.md)

## Proof depends on

- [Weak partial derivatives](../../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md) for integration by parts against zero-trace fields
- [Linear equivalences in finite dimension](../../../../../calculus-in-normed-spaces/local-inversion/linear-equivalences-in-finite-dimension.md) for the weighted and unweighted polynomial norms on the reference simplex
- [Local inverse inequality](../lagrange-elements-and-bramble-hilbert/inverse-inequalities-on-shape-regular-meshes.md) from $L^2(T)$ to the $H^1(T)$ seminorm

## Sources

For the Taylor–Hood setting:

- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 8.8, Theorems 8.8.1 and 8.8.2, pp. 488–496 (not read; unverified).
- [S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed., Springer, 2008](https://doi.org/10.1007/978-0-387-75934-0), Chapter 12, Section 12.6, pp. 346–352 (not read; unverified).
- D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*, 2017–2018 (last modified 22 March 2018), University of Minnesota, MATH 8445–8446, Chapter 8, Section 11.3, pp. 148–149 (not read; unverified). <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>

The main result is derived here.
