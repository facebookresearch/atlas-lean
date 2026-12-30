# Coefficient expansion at a strictly minimal pole of higher order

Fix a Laurent expansion $P/Q=\sum_{r\in\mathbb Z^d}a_r z^r$ with a nonempty open domain of convergence, where $d\ge2$ and $P,Q$ are coprime complex polynomials. Write $q$ for the square-free part of $Q$ and $\partial_d$ for differentiation in its last variable. Fix an integer $p\ge2$. Let $R$ be a compact subset of the real $\ell^1$ unit sphere on which the last coordinate is positive.

For each $u\in R$, suppose the expansion has a strictly minimal contributing point $w=w(u)$ in the complex torus. It must be smooth for the reduced hypersurface $q=0$ and nondegenerate in direction $u$. Assume $\partial_d q(w)\ne0$, while $\partial_d^j Q(w)=0$ for $0\le j<p$ and $\partial_d^p Q(w)\ne0$. Put $m=d-1$. Let $H$ be the Hessian at zero of the normalized implicit angular phase of $q$ at $w$ with pivot $d$ and direction $u$. If $\mu_1,\ldots,\mu_m$ are its eigenvalues listed with algebraic multiplicity, set $\Delta(H)=\prod_{i=1}^m\sqrt{\mu_i}$, taking each root on the principal branch.

There are functions $C_j:R\to\mathbb C$, indexed by $j\ge0$, computable from the derivatives of $P,Q$ at $w$. For every integer $J\ge1$ the following expansion holds uniformly as $\|r\|_1\to\infty$ with $u=r/\|r\|_1\in R$:

$$
a_r=\frac{w^{-r}\,r_d^{\,p-1-m/2}}{(2\pi)^{m/2}\Delta(H)}
\left(\sum_{j=0}^{J-1} C_j(u)r_d^{-j}+O(r_d^{-J})\right).
$$

Here $w^{-r}=\prod_{i=1}^d w_i^{-r_i}$. The first coefficient is

$$
C_0(u)=\frac{(-1)^p\,p\,P(w)}{w_d^p\,\partial_d^p Q(w)}.
$$

In the case $Q=L^p$ with $L$ square-free and $\nabla L(w)\ne0$, it is

$$
C_0(u)=\frac{(-1)^p P(w)}{(p-1)!\,(w_d\,\partial_d L(w))^p}.
$$

## Expansion

- Formulate the residue-polynomial prerequisite for a holomorphically varying pole, not just a fixed univariate pole (Lemma 9.18, p. 271 of the linked authors’ PDF).
- Supply the saddle estimate with a remainder uniform over the compact family of charts for an amplitude polynomial in the last index (Theorem 9.5, p. 264; integral (9.16), p. 272, both in the linked authors’ PDF).

## Depends on

- [Domain of absolute convergence of a Laurent series](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Contributing smooth minimal points](contributing-smooth-minimal-points.md)
- [Implicit angular phase](implicit-angular-phase.md)
- [Nondegeneracy of a smooth critical point](nondegeneracy-of-a-smooth-critical-point.md)

## Proof depends on

- [Stationarity of the implicit logarithmic phase](stationarity-of-the-implicit-log-phase.md)
- [Residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md)
- [Gaussian expansion at a complex stationary saddle](stationary-saddle-gaussian-expansion.md)
- [Residue polynomial for a pole under coefficient extraction](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/pole-residue-polynomial.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, [*Analytic Combinatorics in Several Variables*](https://acsvproject.com/PemantleWilsonMelczer23.pdf), expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors’ PDF. Chapter 9. Theorem 9.5, single strictly minimal point in (9.4) and the following coefficient formula, p. 264; Remark 9.6, p. 265. Point and direction conventions: Definition 6.34, p. 171, and pp. 261–262, Definition 9.2; Hessian: Lemma 8.22, (8.7)–(8.8), p. 256. Proof prerequisites: the local chart on p. 269, Theorem 9.17, Lemma 9.18 (residue derivative and highest power only), and (9.16), pp. 270–272.
