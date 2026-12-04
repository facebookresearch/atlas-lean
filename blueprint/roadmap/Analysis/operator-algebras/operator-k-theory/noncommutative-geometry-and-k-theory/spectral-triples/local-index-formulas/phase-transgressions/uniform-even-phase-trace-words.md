# Uniform trace bounds for even phase words

Use even residue data. Fix even $n\ge2$ with $n>d+1$ and write $N=n+2$, $\beta=1-t$. Let $X_j(t)$ be smooth-core operator families with formal adjoints, continuous order profiles on [0,1], and uniform full-scale bounds on the required compact level ranges, and total orders at most $3\beta-nt+\varepsilon$ for words with N resolvents, or $4\beta-nt+2\varepsilon$ for words with N+1 resolvents. For sufficiently small positive $\varepsilon,\delta$ and some $r>d$, their resolvent words extend H into $H^r$ uniformly in t. After multiplication by $\lambda^{-z}$, the trace norms are bounded by $C|\lambda|^{-1-\eta}$ on a fixed neighborhood of $z=-n/2$, for some $\eta>0$. This covers the Dirac-insertion, dot-Dirac, product-commutator and first parameter-derivative words in the even phase calculation.

## Proof sketch

Give each resolvent smoothing gain $g(t)=\max(\beta-\delta,0)$; its weighted exponent is $g/(2\beta)\le1/2$ when beta>0. Full-scale order composition leaves order at most $1-n+2\varepsilon+(n+4)\delta$, so choose the parameters with $r=n-1-2\varepsilon-(n+4)\delta>d$. The N-resolvent contour exponent at z=−n/2 is at most $-1-N\delta/(2\beta)$ when beta≥delta, and at most $-n/2-2$ otherwise; N+1 resolvents improve this. A smaller z-neighborhood preserves an integrable power. Factor through $\Lambda^{-r}\in S_1$ for the trace norm. The phase coefficients have the required profiles: [D_t,a] has order −t, D_t order beta, dotD_t order beta+epsilon, [Delta_t,a] order beta−t and [D_t,dotD_t]_gr order2beta+epsilon. Resolvent differentiation adds one resolvent and dotDelta_t. All real intermediate levels have already been constructed.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The spectral phase operator family](../phase-calculus/phase-dirac-operator-family.md)
- [Analytic order on all real spectral levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-spectral-analytic-order.md)

## Proof depends on

- [Composition of full-scale analytic orders](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-scale-order-composition.md)
- [Uniform weighted resolvents of the phase Laplacians](../phase-calculus/uniform-phase-laplacian-resolvents.md)
- [The phase commutator has order minus t](../phase-calculus/phase-dirac-commutator-order.md)
- [Differentiation of the phase family on fixed spectral levels](../phase-calculus/phase-family-parameter-derivative.md)
- [Differentiation of phase commutators with an order margin](../phase-calculus/phase-commutator-parameter-derivative.md)
- [Schatten factorization of a positive smoothing bound](../phase-calculus/positive-scale-schatten-factorization.md)
- [Differentiation of phase resolvents on fixed levels](phase-resolvent-parameter-derivative.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Proposition4.14 trace-order proof, pp.95–99; Lemma7.10 and Remark7.11 phase words, pp.114–115; the uniform t=1 margin is specified by the displayed order/contour calculation.
