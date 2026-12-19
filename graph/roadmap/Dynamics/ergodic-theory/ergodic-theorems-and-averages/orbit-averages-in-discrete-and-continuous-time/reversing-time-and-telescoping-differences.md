# Reversing time and telescoping differences

Two changes to a record of observations have especially simple effects. For a real integrable observable and an invertible, bimeasurable, measure-preserving map of a finite measure space, looking backward gives almost everywhere the same limiting mean as looking forward, even when the limit varies between invariant pieces. For an observable that records the change of a potential $u$ in one step, the entire sum reduces to the difference between its two endpoint values. For a probability-preserving map, an integrable change has mean zero along almost every orbit, even if the finite-valued potential itself is not integrable.

## Depends on

- [The finite-measure Birkhoff limit as conditional expectation](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md) specifies the limit to be compared in the two time directions.
- [Observation windows of a flow](observation-windows-for-a-flow.md) give the integral version for reversible continuous time.

## Proof depends on

- [Sublinear endpoint observations](birkhoff-averages-on-infinite-measure-spaces/time-averages-on-an-infinite-measure-space.md) control the last term of a telescoping sum when its potential is integrable.
- [Backward Birkhoff averages have the forward limit](backward-birkhoff-averages.md) supplies the past limit before the time-zero observation is removed.

## Expansion


1. Let $T$ be an invertible, bimeasurable, measure-preserving transformation of a finite measure space and $f\in L^1$ real. The averages over times $0,\ldots,n-1$ and $-1,\ldots,-n$ converge almost everywhere to the same function: $T$ and $T^{-1}$ have the same invariant $\sigma$-algebra modulo null sets. Deduce the same limit for every window $[-m,n)$ of integer times containing the origin or having it as an endpoint, as $m+n\to\infty$ with $m,n\ge0$.
2. For real $f\in L^1$ on a jointly measurable measure-preserving flow of finite total mass, identify the limits as $R\to\infty$ of $R^{-1}\int_0^R f(\phi_t x)\,dt$ and $R^{-1}\int_{-R}^0 f(\phi_t x)\,dt$. Apply the forward theorem to both time directions; their full-action invariant algebras coincide. No such reversal of the maps is assumed for a general semiflow.
3. For a measure-preserving map on a $\sigma$-finite space, if $u\in L^1$ and $f=u\circ T-u$ almost everywhere, show $A_n f=(u\circ T^n-u)/n\to0$ almost everywhere. No inverse map or ergodicity is used.
4. On a probability space allow $u$ to be merely measurable and finite almost everywhere, but require $f=u\circ T-u\in L^1$. The endpoint quotient still tends to zero in probability because $u\circ T^n$ has the law of $u$; its almost-everywhere limit exists by the pointwise theorem for $f$. Identify that limit as zero. In particular, for $0<v<\infty$ almost everywhere with $\log((v\circ T)/v)\in L^1$, conclude $n^{-1}\log v(T^n x)\to0$ almost everywhere.

The backward-average lemma supplies the starting case of item 1, where both one-sided averages start at time zero; the window $[-m,n)$ and items 2–4 remain open.

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=34), E.4.17(2–3) and E.4.19, p. 34; the E.4.19 hint in §4.5, p. 36; E.7.38(1), p. 69. E.4.19 names an undefined $g$ in its integrability hypothesis. The logarithmic statement here specifies the increment used in the hint; the stronger assumption $\log v\in L^1$ suffices as well.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf#page=67), preliminary 2026–27 course, Lemme 2.10 pp. 51–52 and E.15(2,4) p. 67, solution pp. 73–74. The two-sided window is the weighted combination of its past and future pieces.
