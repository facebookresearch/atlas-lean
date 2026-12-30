# Edge multisets realizable as a single s-t walk or trail

The target is the exact integer linear programming claim attributed to Dias, Williams, Mumey and Tomescu (not read; unverified). The bounds and weight indicators below specify the linearization used here.

Let $G=(V,E,f)$ be a [flow network](../flow-network.md) with $n$ vertices and decidable vertex equality. Its directed edges are ordered pairs, and cycles are allowed. The only vertex with no incoming edge is $s$; the only vertex with no outgoing edge is $t$. They need not be distinct. The positive integer flows $f_e$ have equal incoming and outgoing sums at every vertex outside $\{s,t\}$. All edge constraints and sums below concern only edges in $E$.

**One slot.** For a fixed nonnegative integer bound $B$ and nonnegative integer counts $x_e$, require at most one unit of $x$ leaving $s$ and equal incoming and outgoing sums of $x$ outside $\{s,t\}$. A feasible slot also requires nonnegative integer labels $d_v$ and binary selectors $y_e$. Write $Y_v$ for the sum of selectors on edges entering $v$. Require $d_s=1$ and, for $v\ne s$, $Y_v\le 1$ and $d_v\le nY_v$. On every edge $e=(u,v)$ require

$$
y_e\le x_e\le B Y_v,\qquad d_u+1+(n+1)y_e\le d_v+n+1.
$$

Zero counts are feasible at bound zero. This is the unused slot in the [reachability constraints](../is-reach-ilp-feasible-iff.md).

**Single walks and trails.** For a multiset $W$ of network edges, use its multiplicities as $x$ and its cardinality, with repetitions, as $B$. Balance means incoming minus outgoing multiplicity is $-1$ at $s$, $1$ at $t$ and zero elsewhere. The following are equivalent:

- $W$ can be ordered into one nonempty $s$-$t$ [walk](../is-walk-realizable-iff.md).
- $W$ is balanced and each vertex incident to $W$ is reachable from $s$ along edges of $W$.
- $W$ is nonempty and the slot is feasible.

For a set $T\subseteq E$, take its indicator counts and $B=|T|$. The following are equivalent:

- $T$ can be ordered into one nonempty $s$-$t$ [trail](../is-trail-realizable-iff.md), using each edge exactly once.
- $T$ is balanced and every strongly connected component other than $\{t\}$ of the graph on the incident vertices with edge set $T$ has an edge of $T$ leaving it.
- $T$ is nonempty and the slot is feasible.

**Weighted decompositions.** Put $F=\max(1,\sum_{e\in E} f_e)$. For any integer $k\ge 0$ use $k$ slots with bound $F$ and counts $x_{ie}$, binary in the trail case. In each slot $i$ choose one weight $j\in\{1,\ldots,F\}$ by nonnegative integer indicators $b_{ij}$ with $\sum_j b_{ij}=1$. Require nonnegative integer parts $r_{ije}$ satisfying

$$
x_{ie}=\sum_j r_{ije},\qquad r_{ije}\le f_e b_{ij},\qquad \sum_i\sum_j j r_{ije}=f_e.
$$

For [walks](../decomposition-ilp-walk-iff.md) and [trails](../decomposition-ilp-trail-iff.md) respectively, this linear system is feasible if and only if there are at most $k$ nonempty $s$-$t$ walks or trails of the chosen kind with positive integer weights whose weighted traversal counts sum to $f_e$ on every edge. A natural number $m$ is the least feasible $k$ if and only if some [minimum decomposition](../is-minimum-decomposition.md) of that kind has size $m$. Neither minimum is assumed to exist.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Section 2 (Definitions 1–4) and Section 3 (Lemmas 1–3), <https://doi.org/10.48550/arXiv.2209.00042>.
