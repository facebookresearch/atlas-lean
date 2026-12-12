# Hyperfunctions form a flabby sheaf on the real line

For open sets $J\subseteq I\subseteq\mathbb{R}$, restriction maps $\rho_{I,J}:\mathcal{B}(I)\to\mathcal{B}(J)$ make $I\mapsto\mathcal{B}(I)$ a sheaf of complex vector spaces on $\mathbb{R}$, and this sheaf is flabby: for every open $I\subseteq\mathbb{R}$ the restriction $\rho_{\mathbb{R},I}:\mathcal{B}(\mathbb{R})\to\mathcal{B}(I)$ is surjective.

The restriction maps are defined as follows. Let $U$ be a complex neighborhood of $I$, an open set $U\subseteq\mathbb{C}$ with $U\cap\mathbb{R}=I$. Since $I\setminus J$ is closed in $I$ and $I$ is closed in $U$, the set $V=U\setminus(I\setminus J)$ is a complex neighborhood of $J$, and $V\setminus J=U\setminus I$. Because $\mathcal{O}(U)\subseteq\mathcal{O}(V)$ under restriction, the identity of $\mathcal{O}(U\setminus I)$ induces

$$
\rho_{I,J}:\mathcal{O}(U\setminus I)/\mathcal{O}(U)\to\mathcal{O}(V\setminus J)/\mathcal{O}(V),\qquad [F]\mapsto[F].
$$

Under the canonical isomorphisms between the quotients defined by different complex neighborhoods, $\rho_{I,J}$ does not depend on $U$. The theorem states:

1. $\rho_{I,I}=\mathrm{id}$ and $\rho_{J,K}\circ\rho_{I,J}=\rho_{I,K}$ for open $K\subseteq J\subseteq I$, and each $\rho_{I,J}$ commutes with the derivative $D$.
2. (Locality.) If $I=\bigcup_{\alpha\in A}I_\alpha$ with each $I_\alpha$ open and $f\in\mathcal{B}(I)$ satisfies $\rho_{I,I_\alpha}f=0$ for every $\alpha$, then $f=0$.
3. (Gluing.) If $I=\bigcup_{\alpha\in A}I_\alpha$ with each $I_\alpha$ open and $f_\alpha\in\mathcal{B}(I_\alpha)$ satisfy $\rho_{I_\alpha,I_\alpha\cap I_\beta}f_\alpha=\rho_{I_\beta,I_\alpha\cap I_\beta}f_\beta$ for all $\alpha,\beta\in A$, then there is $f\in\mathcal{B}(I)$ with $\rho_{I,I_\alpha}f=f_\alpha$ for every $\alpha$.
4. (Flabbiness.) For every open $I\subseteq\mathbb{R}$, every $g\in\mathcal{B}(I)$ equals $\rho_{\mathbb{R},I}f$ for some $f\in\mathcal{B}(\mathbb{R})$. Consequently $\rho_{I,J}$ is surjective for all open $J\subseteq I$.

The index set $A$ may be empty, in which case $I=\varnothing$ and $\mathcal{B}(\varnothing)=0$.

## Depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [Neighborhood independence of hyperfunctions](hyperfunction-neighborhood-independence.md)

## Proof depends on

- [Sato hyperfunctions on an open subset of the real line](sato-hyperfunction-on-interval.md)
- [Neighborhood independence of hyperfunctions](hyperfunction-neighborhood-independence.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)
- [The `∂̄`-equation on a disc](../../complex-analysis/cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/exists-cont-diff-bar-deriv-eq-on-ball.md)
- [Runge's theorem](../../approximation-theory/runge.md)

## Expansion

A good expansion splits this node into the presheaf property, the locality and gluing axioms, and flabbiness, each on its own page. It needs pages for presheaves and sheaves of vector spaces on a topological space and for flabby sheaves. The gluing and flabbiness proofs need the vanishing of the first cohomology of the sheaf of holomorphic functions on every open subset of $\mathbb{C}$, in the form of the additive Cousin problem for arbitrary, not only two-set, open covers; this rests on solving $\partial u/\partial\bar z=f$ on arbitrary open subsets of $\mathbb{C}$ with locally finite partitions of unity (Hörmander, *An Introduction to Complex Analysis in Several Variables*, §1.4). Flabbiness also uses that $U=\mathbb{C}\setminus(\mathbb{R}\setminus I)$ is a complex neighborhood of $I$ with $U\setminus I=\mathbb{C}\setminus\mathbb{R}$, so that every class in $\mathcal{B}(I)$ is represented by a function holomorphic on $\mathbb{C}\setminus\mathbb{R}$.

## Sources

- Mikio Sato, "Theory of hyperfunctions I", *Journal of the Faculty of Science, University of Tokyo, Section I* 8 (1959), 139–193.
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, §9.1 (hyperfunctions in one variable).
- Akira Kaneko, *Introduction to Hyperfunctions*, Mathematics and Its Applications (Japanese Series), Kluwer Academic Publishers, 1988.
- Mitsuo Morimoto, *An Introduction to Sato's Hyperfunctions*, Translations of Mathematical Monographs 129, American Mathematical Society, 1993.
- Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland Mathematical Library 7, North-Holland, 1990, §1.4.
