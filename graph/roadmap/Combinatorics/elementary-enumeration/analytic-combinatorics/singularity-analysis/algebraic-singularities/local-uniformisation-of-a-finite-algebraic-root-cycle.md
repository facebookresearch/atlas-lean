# Local uniformisation of a finite algebraic-root cycle

Let $P\in\mathbb C[z,y]$ be irreducible with positive $y$-degree, let $\zeta\in E(P)$, and choose $r>0$ so that the punctured disk $0<|z-\zeta|<r$ contains no other exceptional value. Choose $\theta\in\mathbb R$, remove $\{\zeta+se^{i\theta}:0<s<r\}$ from the punctured disk, and call the remaining domain $S$. Suppose $y:S\to\mathbb C$ is holomorphic, satisfies $P(z,y(z))=0$, and approaches some $\eta\in\mathbb C$ as $z\to\zeta$ within $S$. Continue $y$ across the removed segment and successively around $\zeta$; the resulting determinations form a finite orbit, whose size is denoted by $m$. There is a single-valued holomorphic function $g$ on $0<|t|<r^{1/m}$ such that $y(z)=g(t(z))$ for one fixed holomorphic $m$-th root $t(z)$ of $z-\zeta$ on $S$. This function extends holomorphically to $t=0$ with $g(0)=\eta$. If $\omega=e^{2\pi i/m}$, the orbit values above $z\in S$ are $g(\omega^j t(z))$ for $0\le j<m$.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)
- [Exceptional set of an algebraic relation](exceptional-set-of-a-polynomial-relation.md)
- [Analytic continuation along a curve](../../../../../Analysis/complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/analytic-continuation-along-a-curve.md)

## Proof depends on

- [Roots of a polynomial depend continuously on its coefficients](../../../../../Analysis/complex-analysis/zeros-of-polynomials/roots-of-a-polynomial-depend-continuously-on-its-coefficients.md)
- [Continuation away from exceptional values](continuation-off-exceptional-values.md)
- [Analytic continuation along homotopic curves](../../../../../Analysis/complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/continuation-along-homotopic-curves.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/riemann-removable-singularity.md)

## Proof outline

For $z$ sufficiently close to $\zeta$, continuity of polynomial roots separates the roots approaching $\eta$ from the other root clusters, and continuation away from exceptional values permutes this finite cluster. Every loop in the punctured disk is homotopic to a power of a circle around $\zeta$, so homotopy invariance shows that continuation is determined by its winding number. The orbit returns after $m$ circuits, which makes the lifted function $g$ single-valued. On each angular sector of the punctured $t$-disk, $g$ is one member of the orbit; all of them approach $\eta$, so $g$ is bounded near $0$ and the removable-singularity theorem supplies the stated extension.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, the cycle and local-uniformising-parameter argument leading to (79)–(80), printed pp. 496–498. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
