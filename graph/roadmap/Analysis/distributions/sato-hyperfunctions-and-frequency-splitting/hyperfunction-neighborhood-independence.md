# Neighborhood independence of hyperfunctions

Let $I\subseteq\mathbb{R}$ be open and let $U_1\subseteq U_2$ be complex neighborhoods of $I$, that is, open subsets of $\mathbb{C}$ with $U_1\cap\mathbb{R}=U_2\cap\mathbb{R}=I$. Restriction of functions from $U_2\setminus I$ to $U_1\setminus I$ induces a $\mathbb{C}$-linear isomorphism of the two quotient spaces that define hyperfunctions on $I$.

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
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)
- [The `∂̄`-equation on a disc](../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/exists-cont-diff-bar-deriv-eq-on-ball.md)
- [Runge's theorem](../../approximation-theory/runge.md)
- [Cauchy–Riemann criterion for complex differentiability](../../complex-analysis/several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md)

## Expansion

Attach two prerequisites. First, locally finite smooth partitions of unity subordinate to an arbitrary open cover of an open subset of $\mathbb{C}$, here the two-set cover $\{U_1,U_2\setminus I\}$ of $U_2$; the linked page gives only finite partitions summing to $1$ on a compact set. Second, the solvability of $\partial u/\partial\bar z=f$ with $u\in C^\infty(\Omega)$ for every $f\in C^\infty(\Omega)$ on an arbitrary open set $\Omega\subseteq\mathbb{C}$ (Hörmander, *An Introduction to Complex Analysis in Several Variables*, §1.4), obtained from the disc case, Runge approximation and an exhaustion of $\Omega$ by compact sets. With a partition $\varphi_1+\varphi_2=1$ on $U_2$, $\operatorname{supp}\varphi_1\subseteq U_1$ and $\operatorname{supp}\varphi_2\subseteq U_2\setminus I$, the Cousin problem above is solved by $G_2=\varphi_1G-u$ and $H_1=-\varphi_2G-u$, each extended by $0$, where $\partial u/\partial\bar z=G\,\partial\varphi_1/\partial\bar z$ on $U_2$.

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (hyperfunctions in one variable).
- Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland Mathematical Library 7, North-Holland, 1990, §1.4.
- Akira Kaneko, *Introduction to Hyperfunctions*, Mathematics and Its Applications (Japanese Series), Kluwer Academic Publishers, 1988.
- Mikio Sato, "Theory of hyperfunctions I", *Journal of the Faculty of Science, University of Tokyo, Section I* 8 (1959), 139–193.
