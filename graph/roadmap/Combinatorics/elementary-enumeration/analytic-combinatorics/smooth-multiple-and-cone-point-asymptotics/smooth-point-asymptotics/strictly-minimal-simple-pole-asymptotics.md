# Coefficient expansion at a strictly minimal simple pole

Let $P,Q$ be coprime complex polynomials in $d\ge2$ variables with $Q$ square-free, and fix a Laurent expansion $P/Q=\sum_{r\in\mathbb Z^d}a_r z^r$ with a nonempty open [convergence domain](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-convergence-domain.md). Let $R$ be a compact set of real directions of $\ell^1$ norm one with $u_d\ne0$, and use $u=r/\|r\|_1$ in the coefficient formula. For each $u\in R$ assume there is a smooth, strictly [minimal](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md), [nondegenerate](nondegeneracy-of-a-smooth-critical-point.md) [contributing point](contributing-smooth-minimal-points.md) $w=w(u)\in(\mathbb C^*)^d$ with $\partial_d Q(w)\ne0$. Set $m=d-1$, $H=\operatorname{Hess}\phi_{w,u}(0)$ for the normalized [implicit angular phase](implicit-angular-phase.md), and $\sigma=\operatorname{sgn}(r_d)$. There are coefficient functions $C_j(u)$, with $C_0(u)=-P(w)/(w_d\partial_d Q(w))$, such that for every $J\ge1$ one has

$$a_r=w^{-r}\,(2\pi)^{-m/2}\,\sigma\,|r_d|^{-m/2}\,\Delta(\sigma H)^{-1}\left(\sum_{j=0}^{J-1} C_j(u)r_d^{-j}+O(|r_d|^{-J})\right)$$

uniformly for $u\in R$ as $\|r\|_1\to\infty$. Here $\Delta(\sigma H)$ is the product of the principal square roots of the eigenvalues of $\sigma H$. The coefficient functions are computable from derivatives of $P$ and $Q$ at $w$.

## Remarks

The source's claims beyond the statement above. "The square-root of the matrix determinant is the product of the principal branch square-roots of its eigenvalues (which will have nonnegative real parts)." (Theorem 9.4, printed p. 263).

## Depends on

- [Domain of absolute convergence of a Laurent series](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Contributing smooth minimal points](contributing-smooth-minimal-points.md)
- [Implicit angular phase](implicit-angular-phase.md)
- [Nondegeneracy of a smooth critical point](nondegeneracy-of-a-smooth-critical-point.md)

## Proof depends on

- [Residue localisation at a strictly minimal pole](strictly-minimal-torus-surgery.md)
- [Saddle-point form of the local residue integral at a simple pole](saddle-form-of-the-local-residue-integral.md)
- [Stationarity of the implicit logarithmic phase](stationarity-of-the-implicit-log-phase.md)
- [Real part of the phase at a strictly minimal point](phase-real-part-at-a-strictly-minimal-point.md)
- [Gaussian expansion at a complex stationary saddle](stationary-saddle-gaussian-expansion.md)
- [Exponential decay against real powers](exponential-decay-against-real-powers.md), for the exponentially small error terms

## Proof outline

Up to an exponentially small error the coefficient $a_r$ equals the local residue integral $\chi_w(r)$, which is a saddle-point integral with amplitude $A$, $A(0)=C_0(u)$, and phase $\sigma\phi_{w,u}$. The phase vanishes with its gradient at $0$, its real part has a strict minimum there, and its Hessian $\sigma H$ is nonsingular, so the Gaussian expansion at a complex stationary saddle applies with $\lambda=|r_d|$ and $m=d-1$.

## Expansion

The remaining estimate is a Gaussian expansion on the inner angular patches with remainder uniform in $u\in R$, not just a separate expansion for each fixed direction. The normalized coefficients must be computable from the local derivatives, with leading coefficient $-P(w)/(w_d\partial_dQ(w))$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 9, Theorem 9.4, (9.2)–(9.3), printed pp. 263–264, with the choice of the coordinate $d$ ("the critical point equations imply the existence of a coordinate $k$ such that $r_k \ne 0$ and $\tilde Q_{z_k}(w) \ne 0$. Without loss of generality, we may assume this coordinate $k$ is the final coordinate $d$") and Definition 9.2, printed p. 262; §9.1, proof of Theorem 9.5, (9.16) and the application of Theorem 5.2, printed p. 272; §8.4.1, Lemma 8.22, (8.7)–(8.8), printed p. 256, for $H$ as the Hessian of the phase; Ch. 1, the normalized vector $\hat r=r/|r|$ and Definition 1.6 (uniform asymptotic expansions), printed p. 23. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=263)
