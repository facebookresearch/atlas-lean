# Zahl's upper bound for unit distances in three dimensions

For every $\varepsilon>0$ there is a constant $C_\varepsilon$ such that every set of $n\ge1$ distinct points in Euclidean $\mathbb R^3$ spans at most $C_\varepsilon n^{295/197+\varepsilon}$ unit distances. A unit distance here is an unordered pair at Euclidean distance one. The constant may depend on $\varepsilon$ but not on the set or on $n$. The result makes no assertion for $\varepsilon=0$.

## Expansion

Statement prerequisites:

- [Number of unit distances](../../../../part-01/distinct-and-unit-distances/unit-dist-num.md) in the Euclidean metric on $\mathbb R^3$.
- The upper-bound convention $O_\varepsilon$, with $\varepsilon$ fixed while $n$ varies.

Proof prerequisites:

- Incidences between a point set and the unit spheres centered at the points: each unordered pair at distance one contributes two incidences. The bound uses the incidence analysis in Zahl's paper, including the decomposition of three-dimensional circles into arcs that intersect pairwise at most once and the subsequent bounds on circles and point incidences from intersections of spheres. A planar point–circle crossing-number bound on its own would not give the three-dimensional estimate.

## Sources

- J. Zahl, [*Breaking the 3/2 Barrier for Unit Distances in Three Dimensions*](https://doi.org/10.1093/imrn/rnx336), *International Mathematics Research Notices* 2019, no. 20, 6235–6284, Theorem 1.1. The [corrected author's version, arXiv:1706.05118v3](https://arxiv.org/html/1706.05118v3), gives the same statement and the proof in §6. The exponent can also be written $3/2-1/394+\varepsilon$.
- M. Sharir and J. Zahl, [erratum](https://doi.org/10.1093/imrn/rnab119), *International Mathematics Research Notices* 2023, no. 2, 1795–1800, for the correction to the cutting argument. See the dated update in §1 of arXiv:1706.05118v3: it corrects Lemma 3.2 and the proof of Corollary 3.2 without changing Theorem 1.1.
