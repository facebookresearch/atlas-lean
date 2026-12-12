# Bicriticality and 2-Extendability of Fullerene Graphs

Every fullerene graph stays perfectly matchable after deleting any two vertices, every two disjoint edges extend to a perfect matching, and a fullerene on $n$ vertices has at least $n/2+1$ perfect matchings.

A fullerene graph is a finite $3$-connected $3$-regular plane graph all of whose faces are pentagons or hexagons; it has an even number $n\ge 20$ of vertices. A graph $G$ with a perfect matching is bicritical if $G-u-v$ has a perfect matching for every two distinct vertices $u,v$. A connected graph $G$ with at least $6$ vertices and a perfect matching is $2$-extendable if for every two edges $e,f$ with no common endpoint there is a perfect matching of $G$ containing both $e$ and $f$. Let $\Phi(G)$ be the number of perfect matchings of $G$.

Theorem. Every fullerene graph $F$ with $n$ vertices is bicritical and $2$-extendable, and

$$
\Phi(F)\ge\frac{n}{2}+1.
$$

## Context

Perfect matchings of a fullerene are its Kekule structures, and extendability expresses that any two non-adjacent double bonds can be placed simultaneously in some Kekule structure. These robustness properties underlie lower bounds on Kekule counts and resonance energies of carbon cages.

## Depends on

None.

## Proof depends on

- [Cyclic 5-Edge-Connectivity of Fullerene Graphs](fullerene-cyclic-5-edge-connectivity.md)

## Expansion

For $2$-extendability suppose $e,f$ do not extend; then $F'=F-V(e)-V(f)$ has no perfect matching, so by Tutte's theorem some set $X$ has more than $|X|$ odd components in $F'-X$ (by parity at least $|X|+2$). Counting edges leaving the odd components, using $3$-regularity, parity and cyclic edge-connectivity (an odd component containing a cycle sends at least $5$ edges out, an acyclic one is small and sends out many), against the at most $3|X|+8$ edges available at $X\cup V(e)\cup V(f)$ gives a contradiction. Bicriticality follows by the same barrier counting for $F-u-v$, or from Plummer's theorem that a non-bipartite $2$-extendable graph is bicritical (fullerenes contain pentagons, hence are non-bipartite). A $3$-connected bicritical graph is a brick, whose perfect matching polytope has dimension $m-n$ by the Edmonds-Lovasz-Pulleyblank theorem, so it has at least $m-n+1=n/2+1$ vertices, each a perfect matching. Prerequisites: Tutte's $1$-factor theorem, the edge-counting lemma with cyclic edge-connectivity, Plummer's extendability lemma, and the brick dimension formula for perfect matching polytopes.

## Sources

- T. Doslic, On lower bounds of number of perfect matchings in fullerene graphs, Journal of Mathematical Chemistry 24 (1998) 359-364. [doi:10.1023/A:1019195324778](https://doi.org/10.1023/A:1019195324778)
- H. Zhang, F. Zhang, New lower bound on the number of perfect matchings in fullerene graphs, Journal of Mathematical Chemistry 30 (2001) 343-347. [doi:10.1023/A:1015131912706](https://doi.org/10.1023/A:1015131912706)
