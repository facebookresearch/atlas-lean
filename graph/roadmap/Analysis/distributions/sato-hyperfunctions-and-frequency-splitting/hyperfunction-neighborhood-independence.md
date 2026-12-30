# Neighborhood independence of hyperfunctions

Hörmander (§9.1 (not read; unverified)) states that for any open $I\subseteq\mathbb{R}$ and any complex neighborhoods $U_1\subseteq U_2$ of $I$ (open subsets of $\mathbb{C}$ with $U_k\cap\mathbb{R}=I$), restriction induces a $\mathbb{C}$-linear isomorphism of the two quotient spaces that define hyperfunctions on $I$.

Explicitly, restriction maps $\mathcal{O}(U_2\setminus I)$ into $\mathcal{O}(U_1\setminus I)$ and $\mathcal{O}(U_2)$ into $\mathcal{O}(U_1)$, so the map

$$
\rho_{U_1,U_2}:\mathcal{O}(U_2\setminus I)/\mathcal{O}(U_2)\to\mathcal{O}(U_1\setminus I)/\mathcal{O}(U_1),\qquad [F]\mapsto\bigl[F|_{U_1\setminus I}\bigr]
$$

is well defined and $\mathbb{C}$-linear. The theorem states that $\rho_{U_1,U_2}$ is bijective. It commutes with the derivative $D[F]=[F']$, and for complex neighborhoods $U_1\subseteq U_2\subseteq U_3$ of $I$ one has $\rho_{U_1,U_2}\circ\rho_{U_2,U_3}=\rho_{U_1,U_3}$ and $\rho_{U,U}=\mathrm{id}$.

Consequently, for any two complex neighborhoods $U$ and $U'$ of $I$, the open set $U\cap U'$ is again a complex neighborhood of $I$, and $\rho_{U\cap U',U'}^{-1}\circ\rho_{U\cap U',U}$ is a canonical isomorphism from the quotient defined with $U$ to the quotient defined with $U'$. These isomorphisms are compatible with one another, so the space $\mathcal{B}(I)$ of hyperfunctions on $I$ is independent of the complex neighborhood up to canonical isomorphism.

Surjectivity of $\rho_{U_1,U_2}$ is the statement that every $G\in\mathcal{O}(U_1\setminus I)$ can be written as $G=G_2|_{U_1\setminus I}-H_1$ with $G_2\in\mathcal{O}(U_2\setminus I)$ and $H_1\in\mathcal{O}(U_1)$: an additive Cousin problem for the open cover $\{U_1,U_2\setminus I\}$ of $U_2$, whose intersection is $U_1\setminus I$.

## Depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [The additive Cousin problem on an open subset of the plane](../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/additive-cousin-problem-on-a-plane-open-set.md), for surjectivity, with the cover $\{U_1,U_2\setminus I\}$ of $U_2$; the set $U_2\setminus I$ is open, because $I=U_2\cap\mathbb R$ is closed in $U_2$

## Expansion

The two prerequisites, locally finite smooth partitions of unity and the solvability of $\partial u/\partial\bar z=f$ on arbitrary open subsets of $\mathbb C$, are used on the page on the [additive Cousin problem](../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/additive-cousin-problem-on-a-plane-open-set.md). It remains to compare the statement with §9.1 of *The Analysis of Linear Partial Differential Operators I*, cited below.

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (not read; unverified).
- Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland Mathematical Library 7, North-Holland, 1990, §1.4 (not read; unverified).
- Roger Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, 2004, §9.7 (not read; unverified).
