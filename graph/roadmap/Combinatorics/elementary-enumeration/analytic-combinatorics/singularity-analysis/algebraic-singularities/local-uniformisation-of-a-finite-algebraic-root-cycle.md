# Local uniformisation of a finite algebraic-root cycle

Let $P\in\mathbb C[z,y]$ be irreducible with positive $y$-degree, let $\zeta\in E(P)$, and choose $r>0$ so that the punctured disk $0<|z-\zeta|<r$ contains no other exceptional value. Consider a local determination $y$ of a root of $P(z,\cdot)$ that tends to a finite value $\eta$ at $\zeta$. Repeated analytic continuation once around $\zeta$ gives a finite orbit of determinations; let its size be $m$. Then the lifted function $g(t)=y(\zeta+t^m)$ is single-valued and holomorphic for $0<|t|<r^{1/m}$ and extends holomorphically to $t=0$ with $g(0)=\eta$. If $\omega=e^{2\pi i/m}$, the determinations in the orbit are $g(\omega^j t)$ for $0\le j<m$.

## Depends on

- [Algebraic holomorphic germs](algebraic-holomorphic-germ.md)
- [Exceptional set of an algebraic relation](exceptional-set-of-algebraic-relation.md)
- [Analytic continuation along a curve](../../../../../Analysis/complex-analysis/analytic-function-spaces/analytic-continuation-and-monodromy/analytic-continuation-along-a-curve.md)

## Proof depends on

- [Continuation away from exceptional values](continuation-off-exceptional-values.md)
- [Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities/riemann-removable-singularity.md)

## Proof outline

Continuation around the puncture permutes the finitely many roots tending to $\eta$, so a determination returns after $m$ circuits. The substitution $z-\zeta=t^m$ removes this finite monodromy. The resulting holomorphic function has finite limit $\eta$ at $t=0$, so the singularity there is removable.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, §VII.7.1, the cycle and local-uniformising-parameter argument leading to (79)–(80), printed pp. 496–498. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
