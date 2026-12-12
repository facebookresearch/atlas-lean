# Anti-Kekule Number of Fullerenes Equals Four

For every fullerene graph, the smallest number of edges whose removal leaves a connected graph with no perfect matching is exactly $4$.

A fullerene graph is a finite $3$-connected $3$-regular plane graph all of whose faces are pentagons or hexagons. For a connected graph $G$ with a perfect matching, a set $S\subseteq E(G)$ is an anti-Kekule set if the graph $G-S$ (same vertex set, edges of $S$ deleted) is connected and has no perfect matching. The anti-Kekule number $\operatorname{ak}(G)$ is the minimum size of an anti-Kekule set.

Theorem. For every fullerene graph $F$,

$$
\operatorname{ak}(F)=4.
$$

That is, for every set $S$ of at most $3$ edges with $F-S$ connected, $F-S$ has a perfect matching, and some set of $4$ edges leaves a connected graph without a perfect matching.

## Context

The anti-Kekule number measures how many bonds must be broken to destroy all Kekule structures of a molecule without fragmenting it, a robustness measure for the resonance of carbon cages. The theorem shows every fullerene, whatever its size, has the same value.

## Depends on

None.

## Proof depends on

- [Cyclic 5-Edge-Connectivity of Fullerene Graphs](fullerene-cyclic-5-edge-connectivity.md)
- [Bicriticality and 2-Extendability of Fullerene Graphs](fullerene-bicritical-2-extendable.md)

## Expansion

For the upper bound pick a vertex $v$ with neighbours $a,b,c$ and delete the two edges at $a$ other than $av$ and the two edges at $b$ other than $bv$; then $a$ and $b$ are pendant vertices attached only to $v$, so no perfect matching exists, while the graph stays connected because $F-a-b$ is connected by $3$-connectivity and $v$ keeps its edge to $c$ (girth $5$ ensures $a,b$ are non-adjacent, so exactly four edges are removed). For the lower bound suppose $|S|\le 3$, $F-S$ connected and without perfect matching; Tutte's theorem gives a barrier $X$ with at least $|X|+2$ odd components in $F-S-X$, and counting the edges between odd components and $X$ together with the edges of $S$, using $3$-regularity, cyclic $5$-edge-connectivity and the extendability of fullerenes, yields a contradiction. Prerequisites: Tutte's $1$-factor theorem, the connectivity check for the upper-bound construction, the barrier edge-counting lemma, and the cited cyclic edge-connectivity and extendability results.

## Sources

- Q. Yang, D. Ye, H. Zhang, Y. Lin, On the anti-Kekule number of fullerenes, MATCH Communications in Mathematical and in Computer Chemistry 67 (2012) 281-288. [MATCH article PDF](https://match.pmf.kg.ac.rs/electronic_versions/Match67/n2/match67n2_281-288.pdf)
- D. Vukicevic, N. Trinajstic, On the anti-Kekule number and anti-forcing number of cata-condensed benzenoids, Journal of Mathematical Chemistry 43 (2008) 719-726. [doi:10.1007/s10910-006-9223-5](https://doi.org/10.1007/s10910-006-9223-5)
