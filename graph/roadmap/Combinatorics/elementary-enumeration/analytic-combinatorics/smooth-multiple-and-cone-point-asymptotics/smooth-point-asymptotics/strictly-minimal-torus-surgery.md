# Residue localisation at a strictly minimal pole

Let $F=P/Q$ be reduced in $d\ge2$ variables, and let $a_r$ be the coefficients of a fixed convergent Laurent expansion. Let $R$ be a compact set of real directions of $\ell^1$ norm one with $u_d\ne0$, and write $u=r/\|r\|_1$ for each nonzero coefficient index under consideration. Suppose for every $u\in R$ there is a strictly minimal, smooth, nondegenerate contributing point $w=w(u)$ in the complex torus. Assume $\partial_d q(w)\ne0$ for the square-free part $q$ of $Q$, and let $t=g(z')$ be its local zero sheet with $g(w')=w_d$ for $z'=(z_j)_{j<d}$. Write $d\log z'=\bigwedge_{j<d} dz_j/z_j$ in coordinate order, and let $\Psi_{r_d}(z')$ be the residue of $F(z',t)t^{-r_d-1}$ at the sheet. One can choose small angular patches $N_w$ containing $w'$ in the product torus of radii $(|w_j|)_{j<d}$ such that the local integral $\chi_w(r)=-\operatorname{sgn}(r_d)(2\pi i)^{1-d}\int_{N_w}(z')^{-r'}\Psi_{r_d}(z')\,d\log z'$ satisfies $|w^r(a_r-\chi_w(r))|=O(e^{-c\|r\|_1})$ for some $c>0$, uniformly as $\|r\|_1\to\infty$ with $u\in R$. Here $r'=(r_j)_{j<d}$ and the patches carry increasing-angle orientation.

## Depends on

- [Domain of absolute convergence of a Laurent series](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-convergence-domain.md)
- [Log-modulus fibres](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/log-modulus-fibre.md)
- [Minimal points of a Laurent expansion](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/minimal-point-of-a-laurent-expansion.md)
- [Contributing smooth minimal points](contributing-smooth-minimal-points.md)
- [Nondegeneracy of a smooth critical point](nondegeneracy-of-a-smooth-critical-point.md)
- [Residue of a function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/residue.md)

## Proof depends on

- [Laurent coefficients from a log-modulus fibre](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/laurent-coefficients-on-a-fibre.md)
- [Logarithmic convexity of Laurent convergence](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/log-convex-laurent-convergence.md)
- [Nonremovable singularities of a reduced rational function](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/singular-locus-of-reduced-rational-function.md)
- [Convergence-boundary fibres meet the singular locus](../../diagonals-amoebas-and-minimal-points/laurent-domains-and-minimal-points/boundary-fibres-meet-the-singular-locus.md)
- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)
- [Logarithmic equations for a smooth critical point](logarithmic-critical-equations.md)
- [Residue theorem for a curve winding once around its inside](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §9.1, the one-coordinate contour argument (9.10)–(9.14) in the proof of Theorem 9.17, printed pp. 269–271, before the quadratic saddle evaluation on p. 272; compare its use in (9.19), printed p. 293; convergence-component inputs in §6.1, Theorem 6.4, printed pp. 152–157, and §6.4, Lemma 6.31 and the first assertion of Proposition 6.33, printed pp. 169–171. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=269).
