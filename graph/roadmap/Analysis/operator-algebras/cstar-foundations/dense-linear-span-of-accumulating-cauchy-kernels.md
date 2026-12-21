# Uniform density of the linear span of Cauchy kernels with accumulating poles

Let $U\subset\mathbb C\setminus\mathbb R$ be invariant under conjugation. Suppose distinct points of $U$ converge to a point $a\in\mathbb C\setminus\mathbb R$; the limit need not belong to $U$. For $z\in U$ set $k_z(t)=(t-z)^{-1}$ on $\mathbb R$. Every continuous complex function on $\mathbb R$ tending to zero at both ends is a uniform limit of finite complex linear combinations of the $k_z$. No products or repeated poles are required in the approximants.

## Depends on

- [C*-algebra, not necessarily with an identity element](cstar-algebra.md): $C_0(\mathbb R)$ is taken with the supremum norm and pointwise conjugation. It is the target space; the proposed dense subspace is only a linear span.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): continuity on the real line is in its usual topology.

## Proof depends on

- [Partial fraction decomposition over $\mathbb{C}$](../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md): for distinct poles $z_1,\ldots,z_d$ the product of the $k_{z_j}$ is a linear combination of these same kernels: the coefficient of $k_{z_j}$ is $1/\prod_{i\ne j}(z_j-z_i)$. After clearing denominators the two sides are polynomials of degree at most $d-1$ agreeing at all $d$ distinct poles. Write $V$ for the uniform closure of the proposed span. For $m+n>0$ choose at each stage $m$ distinct poles tending to $a$ and $n$ distinct poles tending to $\bar a$ from the conjugate sequence; the two clusters are disjoint eventually. Since $\|k_z-k_a\|_\infty\le |z-a|/(|\operatorname{Im}z|\,|\operatorname{Im}a|)$, products of these distinct-pole kernels converge uniformly to $k_a^m k_{\bar a}^n$. Thus every such monomial belongs to $V$. This does not assume that $V$ is already an algebra.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): compactify $\mathbb R$ by adding one point whose basic neighborhoods contain both tails outside $[-R,R]$. The resulting space is compact since a closed interval is compact. Extend $k_a$ and each target by zero at that point.
- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): $k_a$ separates the finite points by injectivity, and never takes its value at infinity at a finite point. Also $\bar k_a=k_{\bar a}$. Thus unital polynomials in these two coordinates uniformly approximate the extended target. From each approximant subtract its value at infinity: this at most doubles the error and removes precisely the constant term. The resulting positive-degree terms belong to $V$, so the target does as well.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=73), AMS Graduate Studies in Mathematics 157 (2014), §1.7. Density of this linear span is posed as an exercise in Problem 1.23, printed p. 61; Theorem 1.17 and Corollary 1.18, p. 60, supply the approximation result.
