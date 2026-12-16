# Pach–Sharir incidence bound for curves with k degrees of freedom

Points and simple curves with k degrees of freedom have O(m^{k/(2k-1)} n^{(2k-2)/(2k-1)} + m + n) incidences, generalizing the Szemerédi–Trotter theorem from lines to well-behaved curves.

**Theorem (Pach and Sharir, 1998).** Let $k \ge 1$ and $s \ge 1$ be integers. A *simple curve* is a subset of the plane homeomorphic to a closed interval, an open interval or a circle. A class $\Gamma$ of simple curves has *$k$ degrees of freedom and multiplicity type $s$* if (a) for any $k$ distinct points at most $s$ curves of $\Gamma$ pass through all of them, and (b) any two distinct curves of $\Gamma$ meet in at most $s$ points. There is a constant $c(k, s)$ such that for every set $\mathcal{P}$ of $m$ distinct points and every set $\mathcal{C} \subseteq \Gamma$ of $n$ distinct curves, the number $I(\mathcal{P}, \mathcal{C})$ of pairs $(p, \gamma)$ with $p \in \gamma$ satisfies

$$
I(\mathcal{P}, \mathcal{C}) \le c(k, s)\,\bigl(m^{k/(2k-1)}\, n^{(2k-2)/(2k-1)} + m + n\bigr).
$$

For example, lines, unit circles, circles and graphs of polynomials of degree $D$ have $2$, $2$, $3$ and $D + 1$ degrees of freedom, with multiplicity types $1$, $2$, $2$ and $D$. For $k = 2$ the bound is $O(m^{2/3} n^{2/3} + m + n)$, and for $k = 1$ condition (a) alone gives $I \le s\,m$.

## Expansion

Cutting each closed curve at a point outside $\mathcal{P}$ preserves (a), (b) and the incidences, so all curves may be taken to be open arcs. Two basic tools are used. The Kővári–Sós–Turán bound, valid because the incidence graph contains no $K_{k, s+1}$, gives $I \le s^{1/k}(m - k + 1) n^{1 - 1/k} + (k - 1) n$. Székely's crossing lemma for multigraphs says that a multigraph drawn in the plane with edge multiplicity at most $M$ and $E \ge 5VM$ has at least $E^3/(100 V^2 M)$ crossings.

Points of degree at most half the average carry at most half the incidences. The others are split into dyadic degree classes $P_j$ with degree about $d_j$, and classes with $|P_j|^k < n/2^j$ contribute $O(n)$ by the Kővári–Sós–Turán bound. For each remaining class, curves with fewer than $k$ points of $P_j$ are discarded at a cost of $(k - 1) n$. The graph $G_j$ joins two points of $P_j$ separated by at most $k - 2$ points of $P_j$ along a curve, which gives at least $I_j - n$ edges. For $k \ge 3$, condition (a) bounds only the number of curves through $k$ points, not the multiplicity of a pair, so a single pair may be joined along many curves. The proof therefore erases edges of multiplicity above $A\, d_j^{1 - 1/(k-1)}$. A charging argument shows that at least $I_j/16$ edges survive: a bad edge at $p$ lies on a curve through $p$ and $k - 1$ heavy neighbours of $p$, and at most $s$ curves pass through $p$ and a fixed $(k - 1)$-tuple. The remaining edges are thinned by a factor $\binom{k}{2}$ so that no two overlap. Two curves meet in at most $s$ points, so there are at most $s\binom{n}{2}$ crossings. Comparing this with the crossing lemma, or using the few-edges alternative, gives $I_j \le c''(|P_j|^{k/(2k-1)} n^{(2k-2)/(2k-1)} + n)$ or $I_j = O(|P_j|)$, and summing a geometric series over $j$ completes the proof. For $k = 2$ the multiplicity is directly at most $s$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Kővári–Sós–Turán bound for $K_{k, s+1}$-free bipartite graphs
- Székely's crossing lemma for drawn multigraphs with bounded edge multiplicity
- Dyadic decomposition of the points by degree and the consecutive-point multigraph along each curve
- The charging argument that bounds the number of erased high-multiplicity edges using the $k$-point condition

## Depends on

- [The Szemerédi–Trotter theorem](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/szemeredi-trotter.md)

## Proof depends on

- [The Szemerédi–Trotter theorem](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/szemeredi-trotter.md)
- [Kővári–Sós–Turán bound](../../../../GraphTheory/extremal-graph-theory/kovari-sos-turan.md)
- [Crossing Number](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number.md)
- [Crossing Number bound of normalization](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number-bound-of-normalization.md)

## Sources

- J. Pach and M. Sharir, "On the number of incidences between points and curves", *Combinatorics, Probability and Computing* 7(1) (1998), 121–127, [https://doi.org/10.1017/s0963548397003192](https://doi.org/10.1017/s0963548397003192) (Theorem in Section 1, proved in Section 2; Proposition in Section 3 on many cells).
