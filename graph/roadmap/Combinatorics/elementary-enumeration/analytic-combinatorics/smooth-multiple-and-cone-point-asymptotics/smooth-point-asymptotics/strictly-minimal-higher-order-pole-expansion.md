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

- Prove that there are a neighborhood $N$ of $w^\circ=(w_1,\ldots,w_{d-1})$ in the torus $T(w^\circ)$ and a holomorphic function $g:N\to\mathbb C$ with $g(w^\circ)=w_d$ and $Q(z^\circ,g(z^\circ))=0$ for every $z^\circ\in N$ (Pemantle, Wilson and Melczer, 2024, Section 9.1, p. 269).
- Prove that for every $z^\circ\in N$ the function $(t-g(z^\circ))^pP(z^\circ,t)/Q(z^\circ,t)$ extends holomorphically to $t=g(z^\circ)$, so that $t\mapsto P(z^\circ,t)/Q(z^\circ,t)$ has at most a pole of order $p$ there (used without proof in Pemantle, Wilson and Melczer, 2024, Section 9.1, proof of Lemma 9.18, p. 271).
- Prove that the residue $\Psi(z^\circ)=\operatorname{Res}_{t=g(z^\circ)}\big(P(z^\circ,t)\,Q(z^\circ,t)^{-1}\,t^{-r_d-1}\big)$ equals $-g(z^\circ)^{-r_d}\Psi_p(z^\circ)$, where $\Psi_p(z^\circ)=\sum_{k=0}^{p-1}\frac{(r_d+1)_{(p-k-1)}}{k!\,(p-k-1)!}R_k(z^\circ)$, $(a)_{(b)}=a(a-1)\cdots(a-b+1)$ and $R_k(z^\circ)=(-g(z^\circ))^{-p+k}\lim_{z_d\to g(z^\circ)}\partial_d^k\big((z_d-g(z^\circ))^pP(z)/Q(z)\big)$ (Pemantle, Wilson and Melczer, 2024, Section 9.1, Lemma 9.18, Eq. (9.15), p. 271).
- Prove that $\Psi_p(z^\circ)$ is a polynomial of degree at most $p-1$ in $r_d$ whose coefficient of $r_d^{p-1}$ is $(-1)^p\,g(z^\circ)^{-p}\,p\,P(z^\circ,g(z^\circ))/\partial_d^pQ(z^\circ,g(z^\circ))$ (Pemantle, Wilson and Melczer, 2024, Section 9.1, Lemma 9.18, p. 271).
- Prove that the substitution $z_j=w_je^{i\theta_j}$ for $1\le j\le m$ turns the residue integral $\chi=-(2\pi i)^{-m}\int_N\Psi(z^\circ)(z^\circ)^{-r^\circ}\,\frac{dz^\circ}{z_1\cdots z_m}$ into $\chi=(2\pi)^{-m}w^{-r}\int_{N'}A(\theta)e^{-r_d\phi(\theta)}\,d\theta$ over a neighborhood $N'$ of $0$ in $\mathbb R^m$, with amplitude $A(\theta)=\Psi_p(w^\circ e^{i\theta})$ and phase $\phi(\theta)=\log\big(g(w^\circ e^{i\theta})/w_d\big)+i(r^\circ\cdot\theta)/r_d$, where $w^\circ e^{i\theta}=(w_1e^{i\theta_1},\ldots,w_me^{i\theta_m})$ and $r^\circ=(r_1,\ldots,r_m)$ (Pemantle, Wilson and Melczer, 2024, Section 9.1, proof of Theorem 9.5, Eq. (9.16), p. 272).
- Prove that $\phi(0)=0$, $\nabla\phi(0)=0$, and that $\operatorname{Re}\phi$ is nonnegative on $N'$ and vanishes only at $0$ (Pemantle, Wilson and Melczer, 2024, Section 8.4, Lemma 8.21, p. 254, for $\phi(0)=0$ and $\nabla\phi(0)=0$; stated without proof in Pemantle, Wilson and Melczer, 2024, Section 9.1, proof of Theorem 9.5, p. 272, for $\operatorname{Re}\phi$).
- Prove that the Hessian of $\phi$ at $0$ is the matrix $H$ of the statement (stated without proof in Pemantle, Wilson and Melczer, 2024, Section 8.4, Lemma 8.22, p. 256).
- Prove that for a fixed analytic amplitude $A$ the integral $\int_{N'}A(\theta)e^{-\lambda\phi(\theta)}\,d\theta$ has the [asymptotic expansion](complex-stationary-saddle-expansion.md) $\sum_{\ell\ge0}c_\ell\lambda^{-m/2-\ell}$ as $\lambda\to\infty$, with $c_0=A(0)(2\pi)^{m/2}/\Delta(H)$ (Pemantle, Wilson and Melczer, 2024, Section 5.1, Theorem 5.2, p. 131).
- Prove that the expansion of the previous step holds with remainders uniform over $u\in R$ for the amplitude $\Psi_p(w^\circ e^{i\theta})$, which is a polynomial of degree $p-1$ in $r_d$ with coefficients depending on $u$ (not covered in Pemantle, Wilson and Melczer, 2024, Section 9.1, proof of Theorem 9.5, p. 272).

## Depends on

- [Domain of absolute convergence of a Laurent series](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Contributing smooth minimal points](contributing-smooth-minimal-points.md)
- [Implicit angular phase](implicit-angular-phase.md)
- [Nondegeneracy of a smooth critical point](nondegeneracy-of-a-smooth-critical-point.md)

## Proof depends on

- [Stationarity of the implicit logarithmic phase](stationarity-of-the-implicit-log-phase.md)
- [Residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md)
- [Gaussian expansion at a complex stationary saddle](complex-stationary-saddle-expansion.md)
- [Residue polynomial for a pole under coefficient extraction](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/pole-residue-polynomial.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, [*Analytic Combinatorics in Several Variables*](https://acsvproject.com/PemantleWilsonMelczer23.pdf), expanded second edition, Cambridge University Press, 2024. Page numbers follow the linked authors’ PDF. Chapter 9. Theorem 9.5, single strictly minimal point in (9.4) and the following coefficient formula, p. 264; Remark 9.6, p. 265. Point and direction conventions: Definition 6.34, p. 171, and pp. 261–262, Definition 9.2; Hessian: Lemma 8.22, (8.7)–(8.8), p. 256. Proof prerequisites: the local chart on p. 269, Theorem 9.17, Lemma 9.18 (residue derivative and highest power only), and (9.16), pp. 270–272.
