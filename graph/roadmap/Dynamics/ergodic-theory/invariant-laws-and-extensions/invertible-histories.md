# The probability law of an invertible history

Let $X$ be compact metric with its Borel sets, $\mu$ a probability, and $T:X\to X$ a surjective Borel map preserving $\mu$. A history records states $x_i$ at every integer time with $Tx_i=x_{i+1}$. The future is determined by the present; the past need not be. Give the set $H$ of histories the trace of the product Borel σ-algebra of $X^{\mathbb Z}$ and write $p_i(x)=x_i$. No continuity of $T$ or compactness of $H$ is required.

## Expansion

- There is a unique history law whose block from $a$ to $b$ has the distribution of $(u,Tu,\ldots,T^{b-a}u)$ for $u\sim\mu$, for all integers $a\le b$. Deleting the earliest state preserves consistency because $T_*\mu=\mu$. Marginalizing an enclosing block therefore gives a well-defined law on each finite set of indices. Extend this projective family to the product; each adjacent pair satisfies the Borel graph constraint almost surely, hence so do all pairs simultaneously. Uniqueness follows because the finite-coordinate cylinders form a generating π-system.
- The left shift $D$ on histories is bimeasurable and invertible with stationary history law, and $p_0D=Tp_0$, $(p_0)_*\widehat\mu=\mu$. If $T$ is itself bimeasurably invertible, $u\mapsto(T^iu)_{i\in\mathbb Z}$ inverts $p_0$.
- Given an invertible probability-preserving system $(Y,\nu,S)$ with measurable inverse and a factor $q:Y\to X$, there is a unique factor to $(H,\widehat\mu,D)$ over $q$, up to null sets. Its $i$th coordinate must be $q(S^iy)$; these coordinates have the prescribed block laws. For a.e. intertwining, intersect the countably many conull sets for integer times before forming histories.
- Strong mixing holds on $H$ exactly when it holds on $X$. It descends by $p_0$. For the lift, $p_{-k}^{-1}\mathcal B_X$ increases with $k\ge0$ and generates the history σ-algebra ([Past coordinates generate the history sigma-algebra](past-coordinates-generate-history.md)). Two events in one such σ-algebra have exactly their base correlation at every lag; approximate arbitrary events in measure, with error uniform in the lag by stationarity.
- The history system of a one-sided iid shift on a finite alphabet is the bilateral iid shift with the same letter law. From a bilateral word form the history whose state at time $i$ is its tail starting at $i$; the inverse reads the first symbol of each tail. Matching block laws identifies the history probability, not the base shift with its extension.

## Depends on

- [Measure-preserving automorphisms](../genericity-of-weak-mixing/automorphism.md)
- [Strong mixing](../mixing/is-mixing.md)
- [Isomorphism modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [One-sided shift](../mixing/shift.md)
- [Bilateral shift](../mixing/two-sided-shift.md)

## Proof depends on

- [Extension of consistent finite-coordinate laws on Polish spaces](../../../Probability/foundations/kolmogorov-extension-theorem/kolmogorov-extension.md)
- [Stationarity of the one-sided product law](../mixing/measure-preserving-shift.md)
- [Past coordinates generate the history sigma-algebra](past-coordinates-generate-history.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2, 2026–27, E.57(1–4), pp. 168–169, and solution, pp. 180–182. The exercise grants the cylinder law; its construction here uses probability extension on the countable product. Part (4) asks for the Bernoulli identification.
