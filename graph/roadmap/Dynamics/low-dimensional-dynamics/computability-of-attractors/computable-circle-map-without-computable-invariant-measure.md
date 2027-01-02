# Some computable map of the circle has no computable invariant probability measure

There is a computable map of the circle none of whose invariant probability measures is computable, although every continuous map of a compact space has invariant measures; on the interval this cannot happen.

Let $S = \mathbb{R}/\mathbb{Z}$ be the unit circle with its standard computable metric structure. A map $T\colon S \to S$ is *computable* if an algorithm with an oracle giving approximations of $x$ outputs approximations of $T(x)$ to any requested precision. A Borel probability measure $\mu$ on $S$ is *computable* if the numbers $\int f \, d\mu$ can be computed uniformly to any precision for $f$ in a fixed countable family of test functions; equivalently, $\mu$ is a computable point of the space of probability measures with the weak topology. A measure is *invariant* if $\mu(T^{-1}A) = \mu(A)$ for every Borel set $A$. A set $K$ is *recursively compact* if it is compact and the finite covers of $K$ by rational balls can be enumerated.

**Theorem (Galatolo–Hoyrup–Rojas).** There is a computable map $T\colon S \to S$ of the unit circle that has no computable invariant probability measure (Proposition 5.1.2 of the source).

By contrast, the source notes that every computable map of the interval $[0, 1]$ has some computable invariant measure, so no such example exists on the interval. The same source gives a computable dynamical system with a physical (SRB) measure that is not computable.

## Depends on


- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Invariant probability measures of a family of maps](../../ergodic-theory/invariant-laws-and-extensions/invariant-probability-measures.md)

## Proof depends on


- [A nonempty recursively compact set without computable points](recursive-compact-without-computable-points.md)
- [A computable bump-sum lift with a prescribed fixed set](computable-bump-sum-circle-lift.md)
- [Invariant probabilities are carried by the fixed set of a right-moving circle lift](circle-bump-map-invariant-concentration.md)
- [Nonempty recursively closed sets have uniformly computable dense sequences](computable-density-recursively-closed-sets.md)

## Expansion

Choose a nonempty recursively compact set $K\subset(0,1)$ with no computable point. To obtain the interval data for the lift, enumerate rational pairs $0<a<b<1$ for which $[a,b]\cap K=\varnothing$. Recursive compactness lets us semidecide this by testing whether $(-1,a)$ and $(b,2)$ cover $K$. The interiors of these closed intervals cover $(0,1)\setminus K$. The weighted bumps and the term moving the endpoints give a computable nondecreasing lift $F$ with $F(1)=F(0)+1$ and $F(x)>x$ exactly off $K$ on $[0,1]$.

The recurrence argument uses eventual nonreturn. Extend the lift by $F(x+1)=F(x)+1$. In each component of $\mathbb R\setminus(K+\mathbb Z)$, every forward lift orbit converges to that component's right endpoint: the iterates increase unless they reach the endpoint, cannot pass it by monotonicity, and cannot converge to an interior point because continuity would make it fixed. Therefore each point in a covering interval eventually stays out of that interval on the circle, since the projected limit belongs to the image of $K$ and the closed covering interval is disjoint from $K$. Poincaré recurrence gives each interval zero mass. The class of $0$ likewise has an orbit converging to the image of $K$ and is not periodic, so it has zero mass. Consequently every invariant probability is supported on the image of $K$.

The remaining measure-side step is to derive, as in Proposition 3.0.5, that the ideal balls meeting the support of a computable probability measure can be enumerated. For a computable probability $\mu$, Lemma 3.0.2 applied to the indicators of ideal balls makes their masses uniformly lower semicomputable: their strict rational lower bounds can be enumerated uniformly in the ball. Thus the balls of positive mass can be enumerated. These are precisely the ideal balls meeting the support, the closed set of points whose open neighborhoods all have positive mass. The computable-density theorem then supplies a computable point in the nonempty support, whereas the image of $K$ has no computable point: a computable circle point other than the class of $0$ has a computable representative in $(0,1)$.

## Sources

- S. Galatolo, M. Hoyrup and C. Rojas, "Dynamics and abstract computability: computing invariant measures", Discrete and Continuous Dynamical Systems 31 (2011), no. 1, 193–212, https://doi.org/10.3934/dcds.2011.29.193; read in arXiv:0903.2385v2 (Proposition 2.6.2, Proposition 5.1.2 and the construction before it in Section 5 of arXiv:0903.2385v2; that version numbers each kind of statement within its subsection, and the numbers agree with the rendered copy).
