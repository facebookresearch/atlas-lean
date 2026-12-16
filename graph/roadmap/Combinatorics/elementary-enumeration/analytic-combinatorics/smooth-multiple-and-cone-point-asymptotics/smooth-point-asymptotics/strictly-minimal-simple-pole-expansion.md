# Coefficient expansion at a strictly minimal simple pole

Let $P,Q$ be coprime complex polynomials in $d\ge2$ variables with $Q$ square-free, and fix a Laurent expansion $P/Q=\sum_{r\in\mathbb Z^d}a_r z^r$ with a nonempty open convergence domain. Let $R$ be a compact set of real directions of $\ell^1$ norm one with $u_d\ne0$, and use $u=r/\|r\|_1$ in the coefficient formula. For each $u\in R$ assume there is a smooth, strictly minimal, nondegenerate contributing point $w=w(u)\in(\mathbb C^*)^d$ with $\partial_d Q(w)\ne0$. Set $m=d-1$, $H=\operatorname{Hess}\phi_{w,u}(0)$ for the normalized implicit angular phase, and $\sigma=\operatorname{sgn}(r_d)$. There are coefficient functions $C_j(u)$, with $C_0(u)=-P(w)/(w_d\partial_d Q(w))$, such that for every $J\ge1$ one has

$a_r=w^{-r}\,(2\pi)^{-m/2}\,\sigma\,|r_d|^{-m/2}\,\Delta(\sigma H)^{-1}\left(\sum_{j=0}^{J-1} C_j(u)r_d^{-j}+O(|r_d|^{-J})\right)$

uniformly for $u\in R$ as $\|r\|_1\to\infty$. The product $\Delta(\sigma H)$ uses one principal square root for each eigenvalue, counted with algebraic multiplicity. The coefficient functions are computable from derivatives of $P$ and $Q$ at $w$.

## Expansion

- Stationary-saddle expansion uniform over the compact family of contributing charts (Theorem 9.4 and §9.1, (9.16)).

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
- [Circle integrals of functions with simple poles](../../../../../Analysis/complex-analysis/cauchy-theory/residues-and-the-argument-principle/residue-theorem/circle-integral-eq-sum-residue-of-simple.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Ch. 9, Theorem 9.4, (9.2)–(9.3), printed pp. 263–264; §9.1, (9.16) and its saddle calculation, printed p. 272. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=263).
